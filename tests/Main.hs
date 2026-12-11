module Main (main) where

import Data.List ((\\))
import Data.List qualified
import Data.Tuple (swap)
import Test.Hspec
import Test.Hspec.QuickCheck (modifyMaxSuccess)
import Test.QuickCheck

import Data.Algorithm.Assignment (assign)

main :: IO ()
main = hspec spec

spec :: Spec
spec = do
  describe "assign" $ do
    it "returns the empty list if the first collection is empty" $
      assign (\_ _ -> 0) ([] :: [Int]) ([1, 2, 3] :: [Int]) `shouldBe` []
    it "returns the empty list if the second collection is empty" $
      assign (\_ _ -> 0) ([1, 2, 3] :: [Int]) ([] :: [Int]) `shouldBe` []
    it "solves the example from Wikipedia" $ do
      let cost "Alice" "Clean bathroom" = 8
          cost "Alice" "Sweep floors" = 4
          cost "Alice" "Wash windows" = 7
          cost "Bob" "Clean bathroom" = 5
          cost "Bob" "Sweep floors" = 2
          cost "Bob" "Wash windows" = 3
          cost "Dora" "Clean bathroom" = 9
          cost "Dora" "Sweep floors" = 4
          cost "Dora" "Wash windows" = 8
          cost _ _ = 0
      Data.List.sortOn
        fst
        ( assign
            cost
            ["Alice", "Bob", "Dora"]
            ["Clean bathroom", "Sweep floors", "Wash windows"]
        )
        `shouldBe` [ ("Alice", "Clean bathroom"),
                     ("Bob", "Wash windows"),
                     ("Dora", "Sweep floors")
                   ]
    it "pairs every element of the smaller collection once" $
      property $ \(Fun _ cost) (as :: [Int]) (bs :: [Int]) -> do
        let r = assign (curry (unCost . cost)) as bs
        length r === min (length as) (length bs)
          .&&. (fst <$> r) \\ as === []
          .&&. (snd <$> r) \\ bs === []
    modifyMaxSuccess (const 1000) $
      it "finds an assignment of the least total cost" $
        property $ \(Fun _ cost) (Few as) (Few bs) -> do
          let cost' = curry (unCost . cost)
          totalCost cost' (assign cost' as bs) === leastCost cost' as bs
    it "swapping of the collections results in pairings with the same total cost" $
      property $ \(Fun _ cost) (as :: [Int]) (bs :: [Int]) -> do
        let cost0 = curry (unCost . cost)
            cost1 x y = cost0 y x
        totalCost cost0 (assign cost0 as bs)
          === totalCost cost0 (swap <$> assign cost1 bs as)
    it "shuffling of collections results in pairings with the same total cost" $
      property $ \(Fun _ cost) (xs :: [(Int, Int)]) -> do
        let cost' = curry (unCost . cost)
            as = Data.List.nub (fst <$> xs)
            bs = Data.List.nub (snd <$> xs)
        forAll (shuffle as) $ \as' ->
          totalCost cost' (assign cost' as bs)
            === totalCost cost' (assign cost' as' bs)

-- | A cost, mostly of a small range so that ties are frequent.
newtype Cost = Cost{unCost :: Int}
  deriving (Show)

instance Arbitrary Cost where
  arbitrary = Cost <$> frequency [(3, chooseInt (-3, 3)), (1, arbitrary)]
  shrink = fmap Cost . shrink . unCost

-- | A collection small enough to try every assignment of, with elements
-- that often repeat.
newtype Few = Few [Int]
  deriving (Show)

instance Arbitrary Few where
  arbitrary = do
    n <- chooseInt (0, 7)
    Few <$> vectorOf n (chooseInt (0, 9))
  shrink (Few xs) = Few <$> shrink xs

-- | The total cost of an assignment.
totalCost :: (a -> b -> Int) -> [(a, b)] -> Int
totalCost cost = sum . fmap (uncurry cost)

-- | The least total cost of an assignment, by trying every one.
leastCost :: (a -> b -> Int) -> [a] -> [b] -> Int
leastCost cost as bs
  | length as <= length bs =
      minimum [sum (zipWith cost as bs') | bs' <- Data.List.permutations bs]
  | otherwise =
      minimum [sum (zipWith cost as' bs) | as' <- Data.List.permutations as]
