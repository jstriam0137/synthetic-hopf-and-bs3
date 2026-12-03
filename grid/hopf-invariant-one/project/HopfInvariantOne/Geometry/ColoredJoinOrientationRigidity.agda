{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinOrientationRigidity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.Data.FinData.Base as Fin
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import HopfInvariantOne.Geometry.EMModTwoRigidity using (EM-mod2-equivalences-pointwise)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps using (into; pair; boundary)
open import HopfInvariantOne.Geometry.ColoredJoinCells using (Disk)
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops; universal; track; on-sphere)
import HopfInvariantOne.Geometry.ColoredJoinCochainSphere as S
import HopfInvariantOne.Geometry.ColoredJoinCoefficientOrientation as Core
import HopfInvariantOne.Geometry.ColoredJoinSimplexOrientation as O
import HopfInvariantOne.Geometry.ColoredJoinCochainIncidence as I
open import HopfInvariantOne.Geometry.ColoredJoinRadialCoefficients using (loop-chart)

private
  zero-disk : (s : ℕ) (Z : Pointed₀) (d : Disk s) → universal s Z (pt (Loops s Z)) d ≡ pt Z
  zero-disk zero Z tt = refl
  zero-disk (suc s) Z (inl d) = refl
  zero-disk (suc s) Z (inr tt) = refl
  zero-disk (suc s) Z (push d t) i = zero-disk s (Ω Z) d i t
  zero-track : (s : ℕ) (Z : Pointed₀) (b : boundary (pair s)) →
    PathP (λ i → pt Z ≡ zero-disk s Z (into (pair s) b) i) (track s Z (pt (Loops s Z)) b) refl
  zero-track zero Z ()
  zero-track (suc s) Z (inl d) = refl
  zero-track (suc s) Z (inr (inl b)) = refl
  zero-track (suc s) Z (inr (inr tt)) = refl
  zero-track (suc s) Z (inr (push b t)) i j = zero-track s (Ω Z) b i j t
  zero-track (suc s) Z (push b t) = refl

  Maps : Pointed₀ → Pointed₀ → Pointed₀
  Maps A Z = (A →∙ Z) , const∙ A Z
  sphere : (s : ℕ) (Z : Pointed₀) → Loops s Z ≃∙ Maps (cofib∙ (into (pair s))) Z
  sphere s Z .fst = S.equivalence s Z
  sphere s Z .snd = ΣPathP ((funExt λ where
    (inl tt) → refl
    (inr d) → zero-disk s Z d
    (push b t) i → zero-track s Z b i t) , refl)

  restrict : {A B : Pointed₀} (Z : Pointed₀) (e : A ≃∙ B) → Maps B Z ≃∙ Maps A Z
  restrict {A} {B} Z e = isoToEquiv (iso (_∘∙ ≃∙map e) (_∘∙ ≃∙map (invEquiv∙ e)) sec ret) ,
    ΣPathP (refl , sym (rUnit refl))
    where
    sec : (w : A →∙ Z) → (w ∘∙ ≃∙map (invEquiv∙ e)) ∘∙ ≃∙map e ≡ w
    sec w = ∘∙-assoc w _ _ ∙ cong (w ∘∙_) (≃∙→ret/sec∙ e .fst) ∙ ∘∙-idˡ w
    ret : (w : B →∙ Z) → (w ∘∙ ≃∙map e) ∘∙ ≃∙map (invEquiv∙ e) ≡ w
    ret w = ∘∙-assoc w _ _ ∙ cong (w ∘∙_) (≃∙→ret/sec∙ e .snd) ∙ ∘∙-idˡ w

module Positive (n t : ℕ) where
  s = suc n
  Z = EM∙ ℤ/2 (s + t)
  Input = Loops s Z
  B = O.One.B s
  private
    p = loop-chart ℤ/2 s t
    coordinates : EM∙ ℤ/2 t ≃∙ Input
    coordinates = pathToEquiv (cong typ p) , fromPathP (λ i → pt (p i))
    chart : (i : Fin.Fin (suc (suc s))) → Loops s Z ≃∙ Maps (B , inr (inr tt)) Z
    chart i = compEquiv∙ (sphere s Z) (restrict Z (Core.facet-pointed n i))
    same : (i j : Fin.Fin (suc (suc s))) (h : typ Input) →
      chart i .fst .fst h ≡ chart j .fst .fst h
    same i j h = cong (chart i .fst .fst) (sym (secEq (coordinates .fst) h))
      ∙ EM-mod2-equivalences-pointwise t (compEquiv∙ coordinates (chart i)) (compEquiv∙ coordinates (chart j))
          (invEq (coordinates .fst) h)
      ∙ cong (chart j .fst .fst) (secEq (coordinates .fst) h)
  abstract
    facets-agree : (i j : Fin.Fin (suc (suc s))) (h : typ Input) (b : B) →
      I.evaluate s i Z h (O.orientation s i .fst b) ≡ I.evaluate s j Z h (O.orientation s j .fst b)
    facets-agree i j h b = Core.represents s i Z h (O.orientation s i .fst b)
      ∙ cong (λ m → m .fst b) (same i j h)
      ∙ sym (Core.represents s j Z h (O.orientation s j .fst b))
    families-agree : {A : Type₀} (i j : Fin.Fin (suc (suc s))) (h : A → typ Input) →
      (λ (z : A) (b : B) → I.evaluate s i Z (h z) (O.orientation s i .fst b))
      ≡ (λ z b → I.evaluate s j Z (h z) (O.orientation s j .fst b))
    families-agree i j h = funExt λ z → funExt (facets-agree i j (h z))
