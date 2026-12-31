{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiniteStableGroups where

-- Turn finite charts into inputs for the connected-cover induction.
-- The bottom, infinite cyclic group uses the circle as its finite
-- classifying space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; isContr→Iso)
open import Cubical.Foundations.Equiv using (_≃_; invEquiv)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-comm; +-assoc)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Fin.Base using (Fin; fsuc; fzero)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt; isContrUnit)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.EilenbergMacLane1 as B
open import Cubical.HITs.S1.Properties using (isGroupoidS¹)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.Homotopy.Group.Base using (πGr; π'Gr≅πGr)
open import Cubical.Homotopy.Group.PinSn using (πₙSⁿ≅ℤ)
open import Cubical.Algebra.Group.GroupPath using (GroupPath)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv; invGroupEquiv; compGroupEquiv)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import StableStems.Range using (module Stem)
open import FiniteApproximations using (point; void; pushout; FiniteType; via)
open import FiniteTowerSpaces using (module For; sphere)
open import FinitePostnikov using (Small; Below; through)
open import GeneratedFrames using (Generated)
import FundamentalClassifier as Base

private
  module Extra (m : ℕ) where
    u : ⊥ → Unit
    u ()
    f : ⊥ → Fin m
    f ()
    step : Iso (P.Pushout u f) (Fin (suc m))
    Iso.fun step (P.inl _) = fzero
    Iso.fun step (P.inr x) = fsuc x
    Iso.fun step (P.push () i)
    Iso.inv step (zero , p) = P.inl tt
    Iso.inv step (suc k , p) = P.inr (k , p)
    Iso.sec step (zero , tt) = refl
    Iso.sec step (suc k , p) = refl
    Iso.ret step (P.inl tt) = refl
    Iso.ret step (P.inr x) = refl
    Iso.ret step (P.push () i)

finite : (m : ℕ) → FiniteType (Fin m)
finite zero n = via (isoToEquiv no-points) T.∣ void ∣₁
  where
  no-points : Iso ⊥ (Fin 0)
  Iso.fun no-points ()
  Iso.inv no-points ()
  Iso.sec no-points ()
  Iso.ret no-points ()
finite (suc m) n = via (isoToEquiv (Extra.step m))
  (pushout (Extra.u m) (Extra.f m) T.∣ void ∣₁ T.∣ point ∣₁ (finite m n))

contractible : {A : Type} → isContr A → FiniteType A
contractible c n = via (isoToEquiv (isContr→Iso isContrUnit c)) T.∣ point ∣₁

along : {A B : Type} → A ≃ B → FiniteType A → FiniteType B
along e h n = via e (h n)

diagonal : (n : ℕ) → Small (πAb n (S₊∙ (2 + n)))
diagonal n = subst (λ G → FiniteType (B.EM₁ G)) (fst (GroupPath _ _) comparison)
  (along (invEquiv (Base.At.classify (S₊∙ 1) (sphereConnected 1)))
    (along (invEquiv (Tr.truncIdempotent≃ 3 isGroupoidS¹)) (sphere 1)))
  where
  comparison = compGroupEquiv (GroupIso→GroupEquiv (πₙSⁿ≅ℤ 0))
    (invGroupEquiv (GroupIso→GroupEquiv (πₙSⁿ≅ℤ (suc n))))

positive : (s k : ℕ) → FiniteType (fst (Stem.G s 0)) →
  Small (πAb (s + (k + s)) (S₊∙ (2 + (k + s))))
positive s k h = subst (λ q → Small (πAb q (S₊∙ (2 + (k + s)))))
  ((+-assoc k s s) ∙ +-comm (k + s) s)
  (For.em _ (along (fst (GroupIso→GroupEquiv (π'Gr≅πGr (Stem.index s k)
    (S₊∙ (Stem.dimension s k))))) (along (fst (Stem.stabilize s k)) h)) 1)

-- A single input for each lower positive stem suffices. Freudenthal
-- transports those inputs to the chosen sphere, in any stable degree.
Inputs : ℕ → Type₁
Inputs r = (s : ℕ) → suc s < r → FiniteType (fst (Stem.G (suc s) 0))

at-sphere : (r n : ℕ) → r < suc n → Inputs r → Below n r (S₊∙ (2 + n))
at-sphere r n le a zero h = diagonal n
at-sphere r n le a (suc s) h = subst (λ m → Small (πAb (suc s + m) (S₊∙ (2 + m))))
  e (positive (suc s) k (a s h))
  where
  open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; suc-<; pred-≤-pred)
  z : suc s ≤ n
  z = ≤-trans (suc-< h) (pred-≤-pred le)
  k = fst z
  e = snd z

stable : (r : ℕ) → Inputs r → Generated (πAb (r + r) (S₊∙ (2 + r)))
stable r h = through r r (S₊∙ (2 + r)) (sphereConnected (2 + r)) (sphere (2 + r))
  (at-sphere r r (0 , refl) h)
