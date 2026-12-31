{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThreeCellVanishing where

-- Null tracks above the last cell are determined one degree later.
-- The comparison holds for arbitrary sources and coefficients.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit; assoc; rCancel; lUnit)
open import Cubical.Foundations.Isomorphism using (Iso; compIso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_; <→≢; <-trans)
open import Cubical.HITs.Susp using (Susp∙; ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (ΩfunExtIso)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Cells
open import ThreeCellNormalized using (D; module Stage)
open import MarkedTripleRise using (twice)
open IsGroupHom

abstract
  same : {X : Pointed₀} (G : AbGroup ℓ-zero) (n : ℕ)
    (gap : (x : coHomRed n G X) → x ≡ 0ₕ∙ n) →
    {f : X →∙ EM∙ G (suc n)} (p q : f ≡ const∙ _ _) → T.∥ p ≡ q ∥₁
  same {X} G n gap {f} p q = T.map cancel (Iso.fun ST.PathIdTrunc₀Iso
    (zero ST.∣ Iso.fun e (sym p ∙ q) ∣₂ ∙ sym (zero ST.∣ Iso.fun e refl ∣₂)))
    where
    module S = LES.Suspension G n
    e : Iso (const∙ X (EM∙ G (suc n)) ≡ const∙ X (EM∙ G (suc n))) (Susp∙ (typ X) →∙ (EM∙ G (suc n)))
    e = compIso (ΩfunExtIso X (EM∙ G (suc n))) (ΩSuspAdjointIso {A = X} {B = (EM∙ G (suc n))})
    zero : (x : coHomRed (suc n) G (Susp∙ (typ X))) → x ≡ 0ₕ∙ (suc n)
    zero x = sym (S.up-down x) ∙ cong (fst S.up) (gap _) ∙ pres1 (snd S.up)
    cancel : Iso.fun e (sym p ∙ q) ≡ Iso.fun e refl → p ≡ q
    cancel t = rUnit p ∙ cong (p ∙_) (sym loop) ∙ assoc p (sym p) q
      ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)
      where
      loop : sym p ∙ q ≡ refl
      loop = sym (Iso.ret e _) ∙ cong (Iso.inv e) t ∙ Iso.ret e refl

  above : (d : ℕ) → 62 < suc d → (u : coHomRed (2 + d) ℤ/2 D) → u ≡ 0ₕ∙ (2 + d)
  above d h u = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
    ∙ cong (fst H.connecting) (Sphere.Initial.other-degree 61 d (λ q → <→≢ h (sym q)) v)
    ∙ pres1 (snd H.connecting) }) (H.kernel-quotient-image-connecting u
      (Cells.At.vanishes 59 59 (twice 59) d
        (λ q → <→≢ (<-trans (1 , refl) h) (sym q))
        (λ q → <→≢ (<-trans (<-trans (1 , refl) h) (0 , refl)) (sym q)) _))
    where module H = LES.Sequence Stage.c ℤ/2 (suc d)
