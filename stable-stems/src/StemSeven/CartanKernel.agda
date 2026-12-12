{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CartanKernel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Join as J
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base
open import StemSeven.EvenProjective using (K; X; o; module P)

private
  module CartanCircle where
    -- Simultaneous inversion of two loops of K(ℤ,2) acts trivially on the join.
    open import Cubical.Foundations.Path using (compPathrEquiv;
      sym≡cong-sym; compPathr-cancel; compPathl-cancel; Square→compPath)
    open import Cubical.Foundations.GroupoidLaws
    open import Cubical.Foundations.Isomorphism
    open import Cubical.HITs.S1 using (S¹; base; loop; isGroupoidS¹)
    open import Cubical.HITs.Sn using (S₊; sphereConnected)
    open import Cubical.ZCohomology.GroupStructure
    open import Cubical.ZCohomology.Properties using (Kn≃ΩKn+1)
    open import StemSeven.JoinConjugate using (Scales; combine)

    α : typ (Ω K) → typ (Ω K)
    α = cong (-ₖ_ {n = 2})

    circle : typ (Ω K) ≃ S¹
    circle = compEquiv (invEquiv (Kn≃ΩKn+1 {n = 1})) (isoToEquiv (Tr.truncIdempotentIso 3 isGroupoidS¹))

    abstract
      inverse : {T : Type₀} {t : T} (p q : t ≡ t) → p ∙ q ≡ refl → q ≡ sym p
      inverse p q e = sym (compPathl-cancel (sym p) q) ∙ cong (sym p ∙_) e ∙ sym (rUnit _)

      negated : (p : typ (Ω K)) → α p ≡ sym p
      negated p = inverse p (α p) (∙≡+₂ 0 p (α p) ∙ rUnit _
        ∙ cong ((cong₂ _+ₖ_ p (α p)) ∙_) (sym (rCancel≡refl 0))
        ∙ Square→compPath {p = cong₂ _+ₖ_ p (α p)} {q = refl} {r = b} {s = b}
           (λ i j → rCancelₖ 2 (p i) j)
        ∙ cong (_∙ refl) (rCancel≡refl 0) ∙ sym (rUnit refl))
        where
        b : typ (Ω K)
        b = rCancelₖ 2 (0ₖ 2)

    private
      reverse : S¹ → S¹
      reverse base = base
      reverse (loop i) = loop (~ i)

      unit : {X : Type₀} {e : X} (v : e ≡ e) → refl ≡ v →
        Σ[ u ∈ (v ≡ sym v) ] ((q : v ≡ v) → PathP (λ i → u i ≡ u i) (sym q) (cong sym q))
      unit {e = e} v = J {x = refl {x = e}} (λ v _ →
        Σ[ u ∈ (v ≡ sym v) ] ((q : v ≡ v) → PathP (λ i → u i ≡ u i) (sym q) (cong sym q)))
        (refl , sym≡cong-sym)

      natural : {X : Type₀} {e : X} (f : S¹ → e ≡ e) → f base ≡ refl →
        (a : S¹) → f (reverse a) ≡ sym (f a)
      natural f u base = fst (unit _ (sym u))
      natural f u (loop j) i = snd (unit _ (sym u)) (cong f loop) i j

      chart : S¹ ≃ typ (Ω K)
      chart = compEquiv (invEquiv circle) (compPathrEquiv (sym (invEq circle base)))

      at-base : fst chart base ≡ refl
      at-base = rCancel (invEq circle base)

    abstract
      scale : {X : Type₀} {e : X} (f : typ (Ω K) → e ≡ e) → f refl ≡ refl →
        (ω : typ (Ω K)) → f (α ω) ≡ sym (f ω)
      scale f p ω = cong f (negated ω ∙ cong sym (sym path) ∙ sym (natural (fst chart) at-base a))
        ∙ natural (λ x → f (fst chart x)) (cong f at-base ∙ p) a ∙ cong (λ x → sym (f x)) path
        where
        a : S¹
        a = invEq chart ω
        path : fst chart a ≡ ω
        path = secEq chart ω

      invariant : {Y : Type₀} {z : Y} (f : P.coordinates 1 o → z ≡ z) →
        (x : P.coordinates 1 o) → f (J.join→ α α x) ≡ f x
      invariant {Y} {z} f x = sym (Cubical.Foundations.Path.compPathr-cancel a (f (J.join→ α α x)))
        ∙ cong (_∙ a) (combine (Ω K) (Ω K) α α 1 scale scale
          (λ t → f t ∙ sym a) (rCancel a) x)
        ∙ Cubical.Foundations.Path.compPathr-cancel a (f x)
        where
        a : z ≡ z
        a = f (J.inl refl)

-- On K(ℤ,2) every map to a 4-type that vanishes on S²
-- has even parity. The proof compares the two obstructions.
open import Cubical.Foundations.HLevels
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Susp using (congSuspEquiv)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.GroupStructure using (-ₖ_)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import HopfInvariantOne.Geometry.GaneaJoinConnectivity using (connected-join)
open CartanCircle using (α; circle; invariant)
import StemSeven.CompareProjective as C

s : S₊ 2 → X
s a = Tr.∣ a ∣ₕ

abstract
  conn : isConnectedFun 4 s
  conn = elim.isConnectedPrecompose s 4 (λ F → (λ t → Tr.elim (λ z → F z .snd) t) , λ t → refl)

  line : PT.∥ ((u : P.HP 1) → fiber s (fst u)) ∥₁
  line = Dim.along-equiv (invEquiv (compEquiv P.line-suspension (congSuspEquiv circle)))
    (Dim.sphere 2) (λ u → fiber s (fst u)) (λ u → isConnectedSubtr 3 1 (conn (fst u)))

private
  loops : isConnected 2 (typ (Ω K))
  loops = isConnectedPath 2 (isConnectedKn 1) o o
  cells : isConnected 6 (P.coordinates 2 o)
  cells = connected-join 4 2 (connected-join 2 2 loops loops) loops

module On (Y : Type₀) (l : isOfHLevel 6 Y) (f : X → Y) where
  private
    g : X → Y
    g x = f (-ₖ x)
    module D = C.On K f g
    reflect : P.HP 1 → P.HP 1
    reflect (x , t) = (-ₖ x) , J.join→ (cong (-ₖ_ {n = 2})) (cong (-ₖ_ {n = 2})) t

    solve : ((u : P.HP 1) → f (fst u) ≡ f o) → (x : X) → f x ≡ g x
    solve h = D.finish 2 6 cells (isConnectedSubtr 2 1 (isConnectedKn 1))
      (isOfHLevelPath 6 l _ _) (D.compare 1 (f o) refl refl h
        (λ u → h (reflect u)) (λ t → cong (refl ∙_) (sym (invariant (λ v → h (o , v)) t))))

  abstract
    even : ((a : S₊ 2) → f (s a) ≡ f o) → PT.∥ ((x : X) → f x ≡ f (-ₖ x)) ∥₁
    even p = PT.map (λ u → solve (λ v → cong f (sym (snd (u v))) ∙ p (fst (u v)))) line
