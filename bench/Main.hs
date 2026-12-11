module Main (main) where

import Lynceus

import Data.Algorithm.Assignment (assign)

main :: IO ()
main =
  defaultMain
    "bench/bench.record"
    [ group
        "degenerate"
        [ bench "empty first" (nf (uncurry (assign modular)) ([], [1 .. 10])),
          bench "empty second" (nf (uncurry (assign modular)) ([1 .. 10], [])),
          bench "single" (nf (uncurry (assign modular)) ([1], [1]))
        ],
      costs "constant" (\_ _ -> 7),
      costs "modular" modular,
      costs "product" (*),
      costs "negative" (\x y -> negate (x * y)),
      costs "pseudorandom" pseudorandom
    ]

-- | Assign collections of every size with the given cost function.
costs :: String -> (Int -> Int -> Int) -> Group
costs name cost =
  group
    name
    [ bench
        (show a <> "x" <> show b)
        (nf (uncurry (assign cost)) ([1 .. a], [1 .. b]))
    | (a, b) <- sizes
    ]

-- | The sizes of the collections: square, with fewer elements in the
-- first, and with fewer elements in the second.
sizes :: [(Int, Int)]
sizes =
  [ (5, 5),
    (10, 10),
    (20, 20),
    (40, 40),
    (5, 10),
    (10, 20),
    (10, 5),
    (20, 10)
  ]

-- | Costs of both signs that repeat with a short period.
modular :: Int -> Int -> Int
modular x y = x `div` y - x `rem` y + (y * 3) `rem` 4

-- | Costs that follow no pattern.
pseudorandom :: Int -> Int -> Int
pseudorandom x y = (x * 7919 + y * 104729) ^ (3 :: Int) `mod` 1009
