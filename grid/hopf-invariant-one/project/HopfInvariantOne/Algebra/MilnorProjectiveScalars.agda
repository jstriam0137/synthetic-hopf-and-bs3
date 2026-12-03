{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorProjectiveScalars where

-- Boolean coordinates of actual projective-space cohomology. Both
-- addition and the geometric cup product agree with the scalar laws.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Bool.Base using (Bool; true; false; _⊕_; _and_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; 0ₕ)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_; 0ₕ-⌣; ⌣-0ₕ)
import HopfInvariantOne.SteenrodSource.AdmissibleEvaluation as Eval
import HopfInvariantOne.SteenrodSource.CohomologyCartan as Cartan
import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf as RP
import HopfInvariantOne.Serre.FiniteCoefficientTensor as Two
open import Cubical.Data.Nat.Properties using (module PlusBis)
open PlusBis using (_+'_; +'≡+)

X = Eval.Universal.Space 1
module C = Cartan.Construction X
module H (n : ℕ) = AbGroupStr (coHomGr n ℤ/2 X .snd)
gen = RP.eRP∞^
bit : (n : ℕ) → Bool → C.H n
bit n false = 0ₕ n
bit n true = gen n
reindex : {n m : ℕ} (p : n ≡ m) (b : Bool) → subst C.H p (bit n b) ≡ bit m b
reindex p b = fromPathP (cong (λ d → bit d b) p)

add : (n : ℕ) (a b : Bool) → H._+_ n (bit n a) (bit n b) ≡ bit n (a ⊕ b)
add n false b = H.+IdL n (bit n b)
add n true false = H.+IdR n (gen n)
add n true true = Two.cohomology-double-zero X n (gen n)

private
  cup' : (n m : ℕ) (a b : Bool) → _⌣_ {G'' = ℤ/2Ring} {A = X} {n} {m} (bit n a) (bit m b) ≡ bit (n +' m) (a and b)
  cup' n m false b = 0ₕ-⌣ {G'' = ℤ/2Ring} n m (bit m b)
  cup' n m true false = ⌣-0ₕ {G'' = ℤ/2Ring} n m (gen n)
  cup' n m true true = RP.eRP∞^-comp n m

cup : (n m : ℕ) (a b : Bool) → C.cupH⁺ n m (bit n a) (bit m b) ≡ bit (n + m) (a and b)
cup n m a b = C.cupH⁺-source n m (bit n a) (bit m b) ∙ cong (subst C.H (+'≡+ n m)) (cup' n m a b)
  ∙ reindex (+'≡+ n m) (a and b)
