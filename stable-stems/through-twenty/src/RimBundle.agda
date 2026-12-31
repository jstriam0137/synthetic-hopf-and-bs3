{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimBundle where

-- F = fib(S⁴ → J₂(S⁴)), viewed as a bundle over S⁴ with fibre ΩJ₂.
-- Its relative term has two pieces, S⁴ and Σ⁴ΩJ₂.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substEquiv)
import Cubical.HITs.Pushout as P

private module SuspensionBundleCofibre where
  -- Collapsing the fibre over the south pole leaves a half-smash.
  -- Collapsing its spherical section in turn gives the full smash.
  open import Cubical.Foundations.Function using (_∘_; idfun)
  open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv)
  open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
  open import Cubical.Data.Unit using (Unit; tt)
  open import Cubical.Data.Sigma using (_×_; ΣUnit; Σ-cong-equiv-fst)
  open import Cubical.HITs.Susp using (Susp; north; merid; suspFun; congSuspEquiv)
  open import Cubical.HITs.Wedge using (_⋁_; ⋁↪)
  open import Cubical.HITs.SmashProduct using (_⋀_; ⋀CommIso)
  open import StemSeven.NineRunExcision using (quotient)
  import HopfInvariantOne.Geometry.CofiberPushoutMap as Square
  import HopfInvariantOne.Geometry.PushoutCofiberEquivalence as Collapse
  import PairCofiber

  private
    term : {A : Type₀} → A → Unit
    term _ = tt

    vertex : {A : Type₀} → P.cofib (idfun A) ≃ Unit
    vertex = invEquiv (P.pushoutIdfunEquiv term)

  module Retract {X Y : Type₀} (i : X → Y) (r : Y → X) (p : (x : X) → r (i x) ≡ x) where
    private
      module S = Square.Construction term (idfun X) term r i (idfun Unit) (idfun X)
        (λ _ → refl) (λ x → sym (p x))

      source : P.cofib r ≃ P.cofib S.map
      source = compEquiv (P.pushoutIdfunEquiv' S.map)
        (P.pushoutEquiv (idfun _) S.map term S.map
          (idEquiv _) vertex (idEquiv _) refl refl)

    abstract
      split : P.cofib r ≃ Susp (P.cofib i)
      split = compEquiv source (compEquiv (isoToEquiv S.cofiberPushoutIso)
        (compEquiv (P.pushoutEquiv (fst S.left-cofiber-map) (fst S.right-cofiber-map)
          term term (idEquiv _) vertex vertex refl refl) P.PushoutSusp≃Susp))

  module Over (A : Pointed₀) (D : Susp (typ A) → Type₀) (z : D north) where
    Z : Pointed₀
    Z = D north , z
    private
      W = D ∘ fst (P.PushoutSusp≃Susp {A = typ A})
      L = P.PushoutΣL term term W
      R = P.PushoutΣR term term W
      module E = Collapse.Construction L R
      exchange : (typ A × typ Z) ≃ (typ Z × typ A)
      exchange = isoToEquiv (iso (λ a → snd a , fst a) (λ a → snd a , fst a)
        (λ _ → refl) (λ _ → refl))

    i : typ Z → typ Z × typ A
    i y = y , pt A
    s : typ A → P.cofib i
    s a = P.inr (z , a)

    abstract
      total : E.P ≃ Σ (Susp (typ A)) D
      total = compEquiv (invEquiv (P.ΣPushout≃PushoutΣ term term W))
        (Σ-cong-equiv-fst {B = D} P.PushoutSusp≃Susp)

      fibre : Σ Unit (W ∘ P.inr) ≃ typ Z
      fibre = compEquiv (ΣUnit (W ∘ P.inr)) (substEquiv D (sym (merid (pt A))))

      relative : P.cofib E.right ≃ Susp (P.cofib i)
      relative = compEquiv (invEquiv (fst E.right-equivalence))
        (compEquiv (P.pushoutEquiv term L term fst exchange (idEquiv _) (ΣUnit (W ∘ P.inl)) refl refl)
          (Retract.split i fst (λ _ → refl)))

      smash : P.cofib (suspFun s) ≃ Susp (A ⋀ Z)
      smash = quotient 1 s (compEquiv (invEquiv (PairCofiber.At.quotient Z A
        (⋁↪ {A = Z} {B = A}))) (isoToEquiv (⋀CommIso {A = Z} {B = A})))

    Y = E.P
    X = Σ Unit (W ∘ P.inr)
    first : X → Y
    first = E.right

open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; toSusp; suspFun; suspFunComp; suspFunIdFun; Susp; Susp^'; congSuspEquiv)
open import Cubical.HITs.SmashProduct using (SuspSmashCommIso)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import StemSeven.NineRunExcision using (up; compose)
open import RimSphere using (module M; W)
open import RimTriangle using (Power; place; module Arrow)
import SmashTwoSuspensions as Shift
module Bundle = SuspensionBundleCofibre

F = typ M.Q.fib
Y = typ W

d : S₊ 3 → Y
d x = fst (Ω→ M.bottom) (toSusp (S₊∙ 3) x)
private
  D : S₊ 4 → Type₀
  D x = fst M.bottom x ≡ pt M.stage
  module A = Bundle.Over (S₊∙ 3) D (snd M.bottom)

  over : typ A.Z ≃ Y
  over = substEquiv (_≡ pt M.stage) (snd M.bottom)

  abstract
    quotient : P.cofib (suspFun A.s) ≃ Susp^' 4 Y
    quotient = compEquiv A.smash
      (congSuspEquiv (compEquiv (isoToEquiv (SuspSmashCommIso {A = S₊∙ 2} {B = A.Z}))
        (congSuspEquiv (compEquiv (isoToEquiv (Shift.For.two A.Z))
          (congSuspEquiv (congSuspEquiv over))))))

X₀ = A.X
X₁ = A.Y
X₂ = Susp (P.cofib A.i)
j : X₀ → X₁
j = A.first
s : S₊ 4 → X₂
s = suspFun A.s

abstract
  along : (n : ℕ) {X Z : Type₀} → X ≃ Z → Susp^' n X ≃ Susp^' n Z
  along 0 e = e
  along (ℕ.suc n) e = congSuspEquiv (along n e)

  fibre : X₀ ≃ Y
  fibre = compEquiv A.fibre over

  total : X₁ ≃ F
  total = A.total

  relative : P.cofib j ≃ X₂
  relative = A.relative

  top : P.cofib s ≃ Susp^' 4 Y
  top = quotient

  project : (k m n : ℕ) → Power m (Susp^' (18 + k) X₂) →
    Power n (Susp^' (19 + k) F) →
    Power (m · n) (Susp^' (19 + k) Y)
  project k m n u v = place (m · n) (along (19 + k) (invEquiv fibre))
    (Arrow.project k j m n (place m (Arrow.q k j relative) u)
      (place n (along (19 + k) total) v))

private
  pr : P.cofib A.i → S₊ 3
  pr (P.inl _) = north
  pr (P.inr z) = snd z
  pr (P.push z i) = north

  ident : (n : ℕ) {X : Type₀} → up n (idfun X) ≡ idfun _
  ident 0 = refl
  ident (suc n) = cong suspFun (ident n) ∙ suspFunIdFun

retract : X₂ → S₊ 4
retract = suspFun pr

abstract
  section : (k : ℕ) (x : Susp^' k (S₊ 4)) → up k retract (up k s x) ≡ x
  section k = funExt⁻ (sym (compose k retract s) ∙ cong (up k)
    (sym (suspFunComp pr A.s) ∙ suspFunIdFun) ∙ ident k)
