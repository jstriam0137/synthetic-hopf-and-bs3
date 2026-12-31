{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddComplexPlane where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Join as J
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base
open import StemSeven.EvenProjective using (K; X; o; module P)

-- Inversion acts as degree +1 on the top cell of CP².
-- The join calculation is the private argument of StemSeven.CartanKernel.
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

open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.ZCohomology.GroupStructure using (-ₖ_)
open CartanCircle using (invariant)
open import Cubical.HITs.Join using (inl; inr; push)

complex : (n : ℕ) (x : X) → P.coordinates n x → P.coordinates n (-ₖ x)
complex zero x = cong (-ₖ_ {n = 2})
complex (suc n) x = J.join→ (complex n x) (complex zero x)

bar : (n : ℕ) → P.HP n → P.HP n
bar n (x , u) = (-ₖ x) , complex n x u

plane : {Y : Type₀} (f : P.HP 2 → Y) (c : Y)
  (p : (x : P.HP 1) → f (P.inclusion 1 x) ≡ c) →
  (x : P.HP 2) → f x ≡ f (bar 2 x)
plane {Y} f c p = build
  where
  z = f (o , inr refl)
  edge : (x : X) (t : P.coordinates 1 x) (q : o ≡ x) → f (x , inr q) ≡ c
  edge x t q = cong (λ u → f (x , u)) (sym (push t q)) ∙ p (x , t)

  center : (x : X) (q : o ≡ x) → f (x , inr q) ≡ f (bar 2 (x , inr q))
  center x q = J (λ x q → f (x , inr q) ≡ f (bar 2 (x , inr q))) refl q

  agree : (x : X) (q : o ≡ x) (t : P.coordinates 1 x) →
    edge x t q ≡ center x q ∙ edge (-ₖ x) (complex 1 x t) (complex zero x q)
  agree x q = J (λ x q → (t : P.coordinates 1 x) →
    edge x t q ≡ center x q ∙ edge (-ₖ x) (complex 1 x t) (complex zero x q))
    (λ t → sym (compPathr-cancel e (edge o t refl))
      ∙ cong (_∙ e) (sym (invariant (λ u → edge o u refl ∙ sym e) t))
      ∙ compPathr-cancel e (edge o (complex 1 o t) refl)
      ∙ lUnit _ ∙ cong (_∙ edge o (complex 1 o t) refl)
        (sym (JRefl (λ x q → f (x , inr q) ≡ f (bar 2 (x , inr q))) refl))) q
    where
    e = edge o (inl refl) refl

  glueSquare : {a b d e : Y} (u : a ≡ b) (v : d ≡ e) (l : a ≡ c) (r : d ≡ c)
    (w : b ≡ e) → sym u ∙ l ≡ w ∙ (sym v ∙ r) →
    PathP (λ i → u i ≡ v i) (l ∙ sym r) w
  glueSquare {a} {b} {d} {e} u v l r w h = body
    where
    left : (i : I) → u i ≡ c
    left i = compPath-filler' (sym u) l i
    right : (i : I) → v i ≡ c
    right i = compPath-filler' (sym v) r i
    body : PathP (λ i → u i ≡ v i) (l ∙ sym r) w
    body i = _▷_ {A = λ i → u i ≡ v i} (λ j → left j ∙ sym (right j))
      (cong (_∙ sym (sym v ∙ r)) h ∙ compPathr-cancel (sym (sym v ∙ r)) w) i

  build : (x : P.HP 2) → f x ≡ f (bar 2 x)
  build (x , inl t) = p (x , t) ∙ sym (p (bar 1 (x , t)))
  build (x , inr q) = center x q
  build (x , push t q i) = glueSquare (cong (λ u → f (x , u)) (push t q))
    (cong (λ u → f (bar 2 (x , u))) (push t q))
    (p (x , t)) (p (bar 1 (x , t))) (center x q) (agree x q t) i
