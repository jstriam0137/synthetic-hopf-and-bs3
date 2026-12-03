{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.BoundedSmashGhost where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
import Cubical.Data.FinData.Base as Fin
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.FiniteExternalCupComparison as Evaluation
import HopfInvariantOne.Geometry.FiniteExternalCupPowers as Columns
import HopfInvariantOne.Geometry.SmashKunnethFromBoundedBasis as Basis
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)

private
  same-total : (Y : Type₀) (d : ℕ) (u v : Y) (n : ℕ) (f : Fin.Fin n → Y → EM ℤ/2 d) →
    ((i : Fin.Fin n) → f i u ≡ f i v) →
    Evaluation.Sum.total Y ℤ/2 d n f u ≡ Evaluation.Sum.total Y ℤ/2 d n f v
  same-total Y d u v zero f e = refl
  same-total Y d u v (suc n) f e = cong₂ (_+ₖ_ {G = ℤ/2} {n = d}) (e Fin.zero)
    (same-total Y d u v n (λ i → f (Fin.suc i)) (λ i → e (Fin.suc i)))

-- A common restriction of the finite right-hand basis suffices for
-- every left coefficient in the connected range. Paths on the smash
-- axes are retained by the pointed mapping model.
module At (X Y Y′ : Pointed₀) (g : Y′ →∙ Y) (lo width : ℕ) (conn : isConnected (2 + lo) (typ X))
  (basis : Columns.Columns (typ Y) width) where
  private
    module B = Basis.At X Y lo width conn basis
    module A = B.A
    module R = A.From B.D.normalized B.rows
    module D = B.D
    d = lo + suc width
    K = EM∙ ℤ/2 d
    incl = idfun∙ X ⋀→∙ g
  Constant = (i : Fin.Fin D.count) (z : typ Y′) → D.representatives i (g .fst z) ≡ D.representatives i (pt Y)
  module With (constant : Constant) where
    private
      term-equal : (t : A.Model) (x : typ X) (z : typ Y′) →
        A.C.Φ .fst (t .fst .fst x) (g .fst z) ≡ A.C.Φ .fst (t .fst .fst x) (pt Y)
      term-equal t x z = same-total (typ Y) d (g .fst z) (pt Y) D.count
        (λ i → A.C.R.Cup.column i .fst (t .fst .fst x i))
        (λ i → cong (λ a → subst (EM ℤ/2) (B.S.grade lo i)
          (Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = B.S.left lo i} {m = D.right i} (t .fst .fst x i) a)) (constant i z))

      restrict : (t : A.Model) → R.realizes t ∘∙ incl ≡ const∙ (X ⋀∙ Y′) K
      restrict t = ⋀→∙Homogeneous≡ (isHomogeneousEM d) (λ x z →
        R.on-product t x (g .fst z) ∙ term-equal t x z ∙ sym (R.on-product t x (pt Y))
        ∙ cong (R.realizes t .fst) (sym (push (inl x))) ∙ R.realizes t .snd)

    kills : Kills incl d
    kills u = cong (coHomFun∙ {G = ℤ/2} d incl) (sym (secEq B.comparison u))
      ∙ on-model (invEq B.comparison u)
      where
      on-model : (v : ST.∥ A.Model ∥₂) → coHomFun∙ {G = ℤ/2} d incl (B.comparison .fst v) ≡ 0ₕ∙ d
      on-model = ST.elim (λ _ → ST.isSetPathImplicit) (λ t → cong ST.∣_∣₂ (restrict t))
