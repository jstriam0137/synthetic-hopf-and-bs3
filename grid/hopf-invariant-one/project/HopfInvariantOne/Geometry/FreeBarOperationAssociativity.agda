{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeBarOperationAssociativity where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.GradedAbelianTransport as Grade
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as B
import HopfInvariantOne.Geometry.FreeBarPositiveOperationChain as Action
import HopfInvariantOne.Geometry.NativeBarActionDifferential as Native
import HopfInvariantOne.Geometry.FreeBarCoefficientAction as Linear
import HopfInvariantOne.Geometry.BarCompositePrefixTransport as Align

open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
import HopfInvariantOne.Algebra.FreeLeadingChainMapExtensionality as Detect
import HopfInvariantOne.Geometry.FreeBarCoefficientChain as Coef
import HopfInvariantOne.Geometry.FreeBarFusedPrefix as Fused
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Stable

private
  natural : (A D : ℕ → AbGroup ℓ-zero) (f : (k : ℕ) → AbGroupHom (A k) (D k))
    {j k : ℕ} (p : j ≡ k) (x : A j .fst) →
    subst (λ q → D q .fst) p (f j .fst x) ≡ f k .fst (subst (λ q → A q .fst) p x)
  natural A D f {j} p x = J (λ k p → subst (λ q → D q .fst) p (f j .fst x) ≡ f k .fst (subst (λ q → A q .fst) p x))
    (substRefl (f j .fst x) ∙ cong (f j .fst) (sym (substRefl x))) p

module At (range : G.Cutoffs) (a b : ℕ) (α : BasisWord (suc a)) (β : BasisWord (suc b)) (t s : ℕ) where
  private
    u k v : ℕ
    u = suc a + (suc b + t)
    k = a + suc b
    v = suc k + t
    module A (n : ℕ) = Align.At range a b α β t n using (product; align; agrees)
    module S = B.In range t using (B; boundary; differential; unit-leading; free-leading; on-unit)
    module T (d : ℕ) = B.In range d using (B; differential; free-leading; positive-leading)
    module I = Action.At range b β t using (action; on-unit; prefix)
    module O = Action.At range a α (suc b + t) using (action; on-positive)
    module R = Coef.At range k t using (action; value; chain; on-unit)
    module C = Fused.At range a b α β t using (fused)
    δ : u ≡ v
    δ = A.align s
    F Bs : ℕ → ℕ → AbGroup ℓ-zero
    F n d = T.free-leading d n
    Bs n d = T.B d n
    m : (n : ℕ) → AbGroupHom (F n u) (F n v)
    m n = Grade.At.hom (F n) δ
  product : Stable.Operations (suc k) .fst
  product = A.product s
  private
    left : (n : ℕ) → AbGroupHom (S.free-leading n) (T.free-leading v n)
    left n = compGroupHom (compGroupHom (I.action n) (O.action n)) (m n)
    right : (n : ℕ) → AbGroupHom (S.free-leading n) (T.free-leading v n)
    right = R.action product
    module E = Detect.Chain S.B (T.free-leading v) S.boundary S.differential (T.differential v) S.on-unit left right
    commutes : E.Respects left
    commutes n y = sym (natural (F (suc n)) (F n) (λ d → T.differential d n) δ (O.action (suc n) .fst (I.action (suc n) .fst z)))
      ∙ cong (m n .fst) (Native.At.commutes range n a α (suc b + t) (I.action (suc n) .fst z) ∙ cong (O.action n .fst) (Native.At.commutes range n b β t z))
      where
      z : S.free-leading (suc n) .fst
      z = S.unit-leading (suc n) .fst y
    units : E.OnUnits
    units n y = cong (m n .fst) (cong (O.action n .fst) (I.on-unit n y) ∙ O.on-positive n (I.prefix n .fst y))
      ∙ natural (Bs (suc n)) (F n) (λ d → T.positive-leading d n) δ (C.fused n .fst y)
      ∙ cong (T.positive-leading v n .fst) (cong (λ h → h .fst y) (A.agrees n))
      ∙ sym (R.on-unit product n y)
  abstract
    associative : (z : S.free-leading s .fst) →
      m s .fst (O.action s .fst (I.action s .fst z)) ≡ Linear.At.acts-on range k t s z .fst product
    associative z = E.complete commutes (λ n y → R.chain product n (S.unit-leading (suc n) .fst y)) units s z ∙ R.value product s z
