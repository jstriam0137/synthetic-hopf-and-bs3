{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OddComplexTop where

-- The odd difference of a function on CP³ vanishing on CP¹
-- factors through the top cell. No connectivity of the target is needed.
-- The quotient detects maps when the target is 5-connected.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
import Cubical.HITs.Join as J
open import Cubical.HITs.Susp using (congSuspEquiv; Susp; north; south; merid)
open import Cubical.HITs.Sn using (S₊; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.S1 using (isGroupoidS¹)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Properties using (Kn≃ΩKn+1; isConnectedKn)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import HopfInvariantOne.Geometry.GaneaJoinConnectivity using (connected-join)
open import StemSeven.EvenProjective using (K; X; o) renaming (module P to CP)
open import StemSeven.CartanKernel using (line)
open import OddComplexPlane using (bar; plane)
import StemSeven.TopQuotient as Q

L = CP.HP 1
V = CP.HP 3
ι : L → V
ι x = CP.inclusion 2 (CP.inclusion 1 x)

private
  e₁ : typ (Ω K) ≃ S₊ 1
  e₁ = compEquiv (invEquiv (Kn≃ΩKn+1 {n = 1})) (isoToEquiv (Tr.truncIdempotentIso 3 isGroupoidS¹))
  e₃ : CP.coordinates 1 o ≃ S₊ 3
  e₃ = compEquiv (isoToEquiv (J.Iso→joinIso (equivToIso e₁) (equivToIso e₁))) (isoToEquiv (IsoSphereJoin 1 1))
  e₅ : CP.coordinates 2 o ≃ S₊ 5
  e₅ = compEquiv (isoToEquiv (J.Iso→joinIso (equivToIso e₃) (equivToIso e₁))) (isoToEquiv (IsoSphereJoin 3 1))
  total₁ = compEquiv (CP.total-coordinates 1) e₃
  total₂ = compEquiv (CP.total-coordinates 2) e₅

abstract
  line-dim : Dim.Dimension ℓ-zero 2 L
  line-dim = Dim.along-equiv (invEquiv (compEquiv CP.line-suspension (congSuspEquiv e₁))) (Dim.sphere 2)

  plane-dim : Dim.Dimension ℓ-zero 4 (CP.HP 2)
  plane-dim = Dim.along-equiv (invEquiv (CP.Successor.successor 1))
    (Dim.pushout 3 (CP.projection 1) (λ _ → tt)
      (Dim.along-equiv (invEquiv total₁) (Dim.sphere 3))
      (Dim.weaken (Dim.weaken line-dim))
      (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken Dim.unit)))))

  dim : Dim.Dimension ℓ-zero 6 V
  dim = Dim.along-equiv (invEquiv (CP.Successor.successor 2))
    (Dim.pushout 5 (CP.projection 2) (λ _ → tt)
      (Dim.along-equiv (invEquiv total₂) (Dim.sphere 5))
      (Dim.weaken (Dim.weaken plane-dim))
      (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken Dim.unit)))))))

  classify : {A : Type₀} → Dim.Dimension ℓ-zero 6 A → (f : A → X) →
    T.∥ Σ[ v ∈ (A → V) ] ((x : A) → fst (v x) ≡ f x) ∥₁
  classify {A} d f = T.map (λ v → (λ x → f x , v x) , λ _ → refl)
    (d (λ x → CP.coordinates 3 (f x)) λ x →
      let c = isConnectedPath 2 (isConnectedKn 1) o (f x) in isConnectedSubtr 7 1
        (connected-join 6 2 (connected-join 4 2 (connected-join 2 2 c c) c) c))

private
  module Top = Q.Cell 4 (CP.HP 2) (CP.Total 2) (CP.projection 2) plane-dim
  e : V ≃ Top.C
  e = CP.Successor.successor 2
  w = congSuspEquiv total₂
q : V → S₊ 6
q x = fst w (Top.Q (fst e x))

abstract
  detect : (Y : Type₀) (k : isConnected 7 Y) (g h : S₊ 6 → Y) →
    ((x : V) → g (q x) ≡ h (q x)) → T.∥ ((z : S₊ 6) → g z ≡ h z) ∥₁
  detect Y k g h agree = T.map
    (λ a z → cong g (sym (secEq w z)) ∙ a (invEq w z) ∙ cong h (secEq w z))
    (Top.In.detect Y k (λ t → g (fst w t)) (λ t → h (fst w t))
      (λ x → cong (λ t → g (fst w (Top.Q t))) (sym (secEq e x))
        ∙ agree (invEq e x) ∙ cong (λ t → h (fst w (Top.Q t))) (secEq e x)))

module Factor {Y : Type₀} (f : V → Y) (y : Y) (low : (x : CP.HP 2) → f (CP.inclusion 2 x) ≡ y) where
  private
    F : Top.C → Y
    F z = f (invEq e z)
    r : (a : CP.HP 2) → F (P.inl a) ≡ y
    r a = cong f (retEq e (CP.inclusion 2 a)) ∙ low a
    g : Susp (CP.Total 2) → Y
    g north = y
    g south = F (P.inr tt)
    g (merid b i) = (sym (r (CP.projection 2 b)) ∙ cong F (P.push b)) i
    agree : (x : Top.C) → F x ≡ g (Top.Q x)
    agree (P.inl a) = r a
    agree (P.inr _) = refl
    agree (P.push b i) j = compPath-filler' (sym (r (CP.projection 2 b))) (cong F (P.push b)) j i
  opaque
    top : S₊ 6 → Y
    top t = g (invEq w t)
    restrict : (x : V) → top (q x) ≡ f x
    restrict x = cong g (retEq w (Top.Q (fst e x))) ∙ sym (agree (fst e x)) ∙ cong f (retEq e x)

module Cut {Z : Type₀} (z : Z) (f : V → z ≡ z) (h : (x : L) → f (ι x) ≡ refl) where
  Δ : V → z ≡ z
  Δ x = f x ∙ sym (f (bar 3 x))
  private
    low : (x : CP.HP 2) → Δ (CP.inclusion 2 x) ≡ refl
    low x = cong (λ v → v ∙ sym (f (bar 3 (CP.inclusion 2 x))))
      (plane (λ t → f (CP.inclusion 2 t)) refl h x) ∙ rCancel _
  open Factor Δ refl low public
