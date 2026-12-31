{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SphericalBoundary where

-- An observation obtained by transgression of a class which
-- vanishes on spheres vanishes on the kernel of the projection.
-- This is the no-linear-term argument at a geometric fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp.Base using (north; south; merid; suspFun∙)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import HopfInvariantOne.Geometry.FiberCofiberEvaluation as Layer
import HopfInvariantOne.Geometry.CofiberCounit as Cone
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES

module At (k : ℕ) {X L : Pointed₀} (q : X →∙ L) where
  d = suc k
  private
    S = S₊∙ d
    Y = fiber∙ q
    p : Y →∙ X
    p = fst , refl
    module E = Layer.Evaluation q using (evaluation; layer)
    module D = LES.Sequence p ℤ/2 d using (module S; connecting)
    module H = Exact.Functor ℤ/2 (suc d) using (compose; homotopy)
    δ = Cone.connecting∙ (fst p)

    module WithNull (v : S →∙ Y) (h : p ∘∙ v ≡ const∙ _ _) where
      null = funExt⁻ (cong fst h)
      arrow : S₊∙ (suc d) →∙ E.layer
      fst arrow north = inl tt
      fst arrow south = inr (pt X)
      fst arrow (merid a i) = (push (fst v a) ∙ cong inr (null a)) i
      snd arrow = refl

      commute : (a : typ (S₊∙ (suc d))) → fst (δ ∘∙ arrow) a ≡ fst (suspFun∙ (fst v)) a
      commute north = refl
      commute south = refl
      commute (merid a i) j = (cong-∙ (fst δ) (push (fst v a)) (cong inr (null a))
        ∙ sym (rUnit (merid (fst v a)))) j i

      pull : (b : coHomRed d ℤ/2 Y) →
        fst D.S.up (coHomFun∙ d v b) ≡ coHomFun∙ (suc d) arrow (fst D.connecting b)
      pull b = sym (D.S.up-natural v b) ∙ sym (H.homotopy (δ ∘∙ arrow)
        (suspFun∙ (fst v)) commute (fst D.S.up b)) ∙ sym (H.compose arrow δ (fst D.S.up b))

  abstract
    vanishes : (b : coHomRed d ℤ/2 Y) (db : coHomRed (suc d) ℤ/2 L) →
      coHomFun∙ (suc d) E.evaluation db ≡ fst D.connecting b →
      ((z : S₊∙ (suc d) →∙ L) → coHomFun∙ (suc d) z db ≡ 0ₕ∙ (suc d)) →
      (v : S →∙ Y) → ST.∣ p ∘∙ v ∣₂ ≡ ST.∣ const∙ _ _ ∣₂ → coHomFun∙ d v b ≡ 0ₕ∙ d
    vanishes b db bd zero v eq = T.rec (ST.squash₂ _ _) finish (Iso.fun ST.PathIdTrunc₀Iso eq)
      where
      finish : p ∘∙ v ≡ const∙ _ _ → coHomFun∙ d v b ≡ 0ₕ∙ d
      finish h = D.S.up-injective {A = S} (R.pull b
        ∙ cong (coHomFun∙ (suc d) R.arrow) (sym bd)
        ∙ H.compose R.arrow E.evaluation db ∙ zero (E.evaluation ∘∙ R.arrow)
        ∙ sym (IsGroupHom.pres1 (snd (D.S.up {A = S}))))
        where module R = WithNull v h

  -- Evaluate a cohomology class on a spherical homotopy class.
  restrict : coHomRed d ℤ/2 Y → π' d Y → coHomRed d ℤ/2 S
  restrict b = ST.rec ST.squash₂ (λ f → coHomFun∙ d f b)

  abstract
    on-kernel : (b : coHomRed d ℤ/2 Y) (db : coHomRed (suc d) ℤ/2 L) →
      coHomFun∙ (suc d) E.evaluation db ≡ fst D.connecting b →
      ((z : S₊∙ (suc d) →∙ L) → coHomFun∙ (suc d) z db ≡ 0ₕ∙ (suc d)) →
      (x : π' d Y) → isInKer (π'∘∙Hom k p) x → restrict b x ≡ 0ₕ∙ d
    on-kernel b db bd zero = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
      (vanishes b db bd zero)
