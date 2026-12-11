-- |
-- Module      :  Data.Algorithm.Assignment
-- Copyright   :  © 2024–present Mark Karpov
-- License     :  BSD 3 clause
--
-- Maintainer  :  Mark Karpov <markkarpov92@gmail.com>
-- Stability   :  experimental
-- Portability :  portable
--
-- A solution to the assignment problem.
module Data.Algorithm.Assignment
  ( assign,
  )
where

import Control.Monad (when)
import Control.Monad.ST (ST)
import Data.Array (Array)
import Data.Array.Base qualified as A
import Data.Array.ST (STUArray)
import Data.Array.ST qualified as ST
import Data.Array.Unboxed (UArray)
import Data.Tuple (swap)

type Vector s = STUArray s Int Int

type Marks s = STUArray s Int Bool

-- | \(\mathcal{O}(m^2 n)\), where \(m\) and \(n\) are the sizes of the
-- smaller and the larger collection. Assign elements from two collections
-- to each other so that the total cost is minimal. The cost of each
-- combination is given by the first argument and it can be negative. If
-- any of the collections is empty the result is the empty list. The sizes
-- of the collections need not match. Finally, there are no guarantees on
-- the order of elements in the returned list of pairs.
--
-- See: <https://en.wikipedia.org/wiki/Hungarian_algorithm>
assign ::
  -- | How to calculate the cost
  (a -> b -> Int) ->
  -- | The first collection
  [a] ->
  -- | The second collection
  [b] ->
  -- | The resulting optimal assignment (no guarantees about order)
  [(a, b)]
assign _ [] _ = []
assign _ _ [] = []
assign cost as bs
  | length_a <= length_b = assignRows cost length_a as length_b bs
  | otherwise = swap <$> assignRows (flip cost) length_b bs length_a as
  where
    length_a = length as
    length_b = length bs
{-# INLINEABLE assign #-}

-- | Assign every element of the first collection, which is not the larger
-- one, to a distinct element of the second.
assignRows ::
  forall a b. (a -> b -> Int) -> Int -> [a] -> Int -> [b] -> [(a, b)]
assignRows cost n as m bs =
  [ (asArray A.! i, b)
  | (j, b) <- zip [1 ..] bs,
    let i = rows A.! j,
    i /= 0
  ]
  where
    asArray = A.listArray (1, n) as :: Array Int a
    rows = rowsOfColumns $ ST.runSTUArray $ do
      c <- ST.newArray ((1, 1), (n, m)) 0
      let fill !_ [] = return ()
          fill !k (a : as') = fillRow k a bs >> fill (k + m) as'
          fillRow !_ _ [] = return ()
          fillRow !k a (b : bs') = do
            A.unsafeWrite c k (cost a b)
            fillRow (k + 1) a bs'
      fill 0 as
      return c
{-# INLINE assignRows #-}

-- | Find the row assigned to every column of a cost matrix with no more
-- rows than columns, or 0 for a column left unassigned.
--
-- Rows are added one at a time. Each addition grows shortest paths from
-- the new row by reduced costs, which the potentials of rows and columns
-- keep non-negative, until a path reaches an unassigned column, and then
-- flips the assignments along it.
rowsOfColumns :: UArray (Int, Int) Int -> UArray Int Int
rowsOfColumns c = ST.runSTUArray $ do
  let (_, (n, m)) = A.bounds c
  u <- newVector n
  v <- newVector m
  p <- newVector m
  way <- newVector m
  minv <- newVector m
  used <- ST.newArray (0, m) False
  countFromTo 1 n $ \i -> do
    A.unsafeWrite p 0 i
    countFromTo 0 m $ \j -> do
      A.unsafeWrite minv j maxBound
      A.unsafeWrite used j False
    grow c u v p way minv used 0 >>= augment p way
  return p

-- | Extend the shortest paths from the column given until they reach an
-- unassigned column and return it.
grow ::
  -- | Costs
  UArray (Int, Int) Int ->
  -- | Potentials of rows
  Vector s ->
  -- | Potentials of columns
  Vector s ->
  -- | Row assigned to every column
  Vector s ->
  -- | Previous column on the path to every column
  Vector s ->
  -- | Least reduced cost of reaching every column
  Vector s ->
  -- | Columns that the paths have reached
  Marks s ->
  -- | Column to extend the paths from
  Int ->
  ST s Int
grow c u v p way minv used j0 = do
  let (_, (_, m)) = A.bounds c
  A.unsafeWrite used j0 True
  i0 <- A.unsafeRead p j0
  ui0 <- A.unsafeRead u i0
  let row = (i0 - 1) * m - 1
      -- The closest column not reached yet, preferring unassigned ones,
      -- where the flag tells that j1 is known to be unassigned.
      closest !j !delta !j1 !free1
        | j > m = return j1
        | otherwise = do
            reached <- A.unsafeRead used j
            if reached
              then closest (j + 1) delta j1 free1
              else do
                vj <- A.unsafeRead v j
                minvj <- A.unsafeRead minv j
                let cur = A.unsafeAt c (row + j) - ui0 - vj
                when (cur < minvj) $ do
                  A.unsafeWrite minv j cur
                  A.unsafeWrite way j j0
                case compare (min cur minvj) delta of
                  LT -> closest (j + 1) (min cur minvj) j False
                  EQ | not free1 -> do
                    free <- (== 0) <$> A.unsafeRead p j
                    closest (j + 1) delta (if free then j else j1) free
                  _ -> closest (j + 1) delta j1 free1
  j1 <- closest 1 maxBound 0 False
  delta <- A.unsafeRead minv j1
  when (delta /= 0) $
    countFromTo 0 m $ \j -> do
      reached <- A.unsafeRead used j
      if reached
        then do
          i <- A.unsafeRead p j
          modify u i (+ delta)
          modify v j (subtract delta)
        else modify minv j (subtract delta)
  i1 <- A.unsafeRead p j1
  if i1 == 0
    then return j1
    else grow c u v p way minv used j1

-- | Flip the assignments along the path that ends at the given column.
augment ::
  -- | Row assigned to every column
  Vector s ->
  -- | Previous column on the path to every column
  Vector s ->
  -- | Column the path ends at
  Int ->
  ST s ()
augment p way j0 = do
  j1 <- A.unsafeRead way j0
  A.unsafeRead p j1 >>= A.unsafeWrite p j0
  when (j1 /= 0) (augment p way j1)

-- | Apply a function to an element of a vector.
modify :: Vector s -> Int -> (Int -> Int) -> ST s ()
modify vector i f = A.unsafeRead vector i >>= A.unsafeWrite vector i . f
{-# INLINE modify #-}

-- | Allocate a vector of zeros indexed from 0 to the given bound.
newVector :: Int -> ST s (Vector s)
newVector n = ST.newArray (0, n) 0
{-# INLINE newVector #-}

countFromTo :: Int -> Int -> (Int -> ST s ()) -> ST s ()
countFromTo start end action = go start
  where
    go !n = when (n <= end) $ do
      action n
      go (n + 1)
{-# INLINE countFromTo #-}
