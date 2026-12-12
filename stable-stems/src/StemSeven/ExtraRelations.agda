{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ExtraRelations where

-- The two relation columns not realized as observations in W.second.
-- These are expressions on the first-layer generators.
import StemSeven.HighObservationExpressions as W
open W using (e1; e2; e4; e8)
open W.E using (Term; sum; square; zero-term)

r8 : Term 27
r8 = sum (square 4 e4)
  (sum (square 6 e2)
  (sum (square 7 e1) zero-term))

r10 : Term 29
r10 = sum (square 2 e8)
  (sum (square 4 (square 2 e4))
  (sum (square 7 (square 2 e1))
  (sum (square 8 e2) zero-term)))

-- Six explicit lifts of the admissible degree-ten words.
l631 l721 l73 l82 l91 l10 : Term 29
l631 = square 6 (square 3 e1)
l721 = square 7 (square 2 e1)
l73 = square 7 (square 1 e2)
l82 = square 8 e2
l91 = square 9 e1
l10 = sum (square 2 e8) l91

-- Seven kernel elements in the same degree.
k62 k8 k42 k6 k5 k2 k0 : Term 29
k62 = square 6 (square 2 W.r2)
k8  = square 8 W.r2
k42 = square 4 (square 2 W.r4)
k6  = square 6 W.r4
k5  = square 5 W.r5
k2  = square 2 r8
k0  = r10
