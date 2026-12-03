{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorSingleSlotMonoidLaws where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Nat using (ℕ; _+_; +-zero; +-assoc; isSetℕ)
open import Cubical.Data.List.Base using ([])
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.FinData.Base as F
import Cubical.HITs.FreeComMonoids.Base as FC
import HopfInvariantOne.Algebra.MilnorSingleSlotProductIndex as M
import HopfInvariantOne.Algebra.MilnorAdmissibleExponents as E
import HopfInvariantOne.Algebra.MilnorSlotExponentPresentation as Present

private module P = Present.At 1
unit-index : M.Index 0
unit-index = [] , tt , refl
private
  unit-monoid : M.encode unit-index ≡ FC.ε
  unit-monoid = FC.identityₗ FC.ε
  inject : {d : ℕ} {r s : M.Index d} → M.encode r ≡ M.encode s → r ≡ s
  inject {r = r} {s} p = Σ≡Prop (λ xs → isProp× (E.trimmed-prop xs) (isSetℕ _ _))
    (cong (λ v → v F.zero .fst) (sym (Iso.ret P.presentation (M.rows r)) ∙ cong P.decode p ∙ Iso.ret P.presentation (M.rows s)))
  natural : {d e : ℕ} (p : d ≡ e) (r : M.Index d) → M.encode (subst M.Index p r) ≡ M.encode r
  natural {d} p r = J (λ e p → M.encode (subst M.Index p r) ≡ M.encode r) (cong M.encode (substRefl {B = M.Index} r)) p
  prod : {d e : ℕ} (r : M.Index d) (s : M.Index e) → M.encode (M.At.product r s) ≡ M.encode r FC.· M.encode s
  prod r s = M.Decode.reconstruct (M.encode r FC.· M.encode s) (cong₂ _+_ (M.weight r) (M.weight s))
left-unit : {d : ℕ} (r : M.Index d) → M.At.product unit-index r ≡ r
left-unit r = inject (prod unit-index r ∙ cong (FC._· M.encode r) unit-monoid ∙ FC.identityₗ (M.encode r))
right-unit : {d : ℕ} (r : M.Index d) → subst M.Index (+-zero d) (M.At.product r unit-index) ≡ r
right-unit {d} r = inject (natural (+-zero d) (M.At.product r unit-index) ∙ prod r unit-index ∙ cong (M.encode r FC.·_) unit-monoid ∙ FC.identityᵣ (M.encode r))
assoc : {i j k : ℕ} (r : M.Index i) (s : M.Index j) (t : M.Index k) →
  subst M.Index (+-assoc i j k) (M.At.product r (M.At.product s t)) ≡ M.At.product (M.At.product r s) t
assoc {i} {j} {k} r s t = inject (natural (+-assoc i j k) _ ∙ prod r (M.At.product s t) ∙ cong (M.encode r FC.·_) (prod s t)
  ∙ FC.assoc (M.encode r) (M.encode s) (M.encode t) ∙ sym (cong (FC._· M.encode t) (prod r s)) ∙ sym (prod (M.At.product r s) t))
