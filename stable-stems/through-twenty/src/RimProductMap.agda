{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimProductMap where

-- The two product extensions assemble into one map on the
-- 20-skeleton of S⁷ × J₂(S¹⁰).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (north)
open import Cubical.HITs.Wedge using (_⋁_; ⋁↪; fold⋁)
open import Cubical.HITs.Join using (join)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Whitehead using (joinTo⋁; Iso-Susp×Susp-cofibJoinTo⋁; Susp×Susp→cofibW≡)
open import Cubical.Homotopy.Connected
import RimProductColumns as Columns

X = S₊ 7
Y = S₊ 10
W = S₊∙ 10 ⋁ S₊∙ 10
U = join (S₊ 9) (S₊ 9)
edge : U → W
edge = joinTo⋁ {A = S₊∙ 9} {B = S₊∙ 9}

module A = Columns.At (isoToEquiv (IsoSphereJoin 9 9)) (fold⋁ ∘ edge)
open A public using (Z; D)

private
  incl = ⋁↪ {A = S₊∙ 10} {B = S₊∙ 10}
  cell = Iso-Susp×Susp-cofibJoinTo⋁ (S₊ 9) (S₊ 9) north north
  S = P.Pushout edge (λ _ → tt)
  fold : S → typ Z
  fold (P.inl w) = P.inr (fold⋁ w)
  fold (P.inr tt) = P.inl tt
  fold (P.push z i) = P.push z (~ i)

  abstract
    root : (w : W) → Iso.inv cell (P.inl w) ≡ incl w
    root = funExt⁻ (Susp×Susp→cofibW≡ (S₊ 9) (S₊ 9) north north)

    collapse : (t : U) → incl (edge t) ≡ Iso.inv cell (P.inr tt)
    collapse t = sym (root (edge t)) ∙ cong (Iso.inv cell) (P.push t)

    letters : (w : W) → fold (Iso.fun cell (incl w)) ≡ P.inr (fold⋁ w)
    letters w = cong fold (cong (Iso.fun cell) (sym (root w)) ∙ Iso.sec cell (P.inl w))

mixed : X × Y → D
mixed = P.inr

square : Y × Y → D
square t = P.inl (tt , fold (Iso.fun cell t))

module Along {F : Type₀} (c : isConnected 3 F) (a : X → F) (b : Y → F)
  (e : S₊∙ 10 →∙ S₊∙ 10) where
  private
    u = b ∘ fst e
  record Chart : Type₀ where
    field
      j : D → F
      mx : (x : X) → j (mixed (x , north)) ≡ a x
      my : (y : Y) → j (mixed (north , y)) ≡ u y
      sx : (x : Y) → j (square (x , north)) ≡ u x
      sy : (y : Y) → j (square (north , y)) ≡ u y

  module Ext (m : X → Y → F) (l : (x : X) → m x north ≡ a x) (r : (y : Y) → m north y ≡ u y)
    (n : Y → Y → F) (p : (x : Y) → n x north ≡ b x) (q : (y : Y) → n north y ≡ u y) where
    private
      row : Y × Y → F
      row t = n (fst e (fst t)) (snd t)

      P₀ : W → Type₀
      P₀ = λ w → u (fold⋁ w) ≡ row (incl w)
      gl : (x : Y) → P₀ (P.inl x)
      gl x = sym (p (fst e x))
      gr : (y : Y) → P₀ (P.inr y)
      gr y = sym (cong (λ x → n x y) (snd e) ∙ q y)
      L = PathP (λ i → P₀ (P.push tt i)) (gl north) (gr north)
      edge-path : (t : L) → (w : W) → P₀ w
      edge-path t (P.inl x) = gl x
      edge-path t (P.inr y) = gr y
      edge-path t (P.push tt i) = t i

      attach : L → typ Z → F
      attach t (P.inl tt) = row (Iso.inv cell (P.inr tt))
      attach t (P.inr y) = u y
      attach t (P.push v i) = (edge-path t (edge v) ∙ cong row (collapse v)) (~ i)

      make : L → D → F
      make t (P.inl z) = attach t (snd z)
      make t (P.inr (x , y)) = m x y
      make t (P.push (tt , y) i) = r y (~ i)

      realize : L → Chart
      Chart.j (realize t) = make t
      Chart.mx (realize t) = l
      Chart.my (realize t) = r
      Chart.sx (realize t) x = cong (attach t) (letters (P.inl x))
      Chart.sy (realize t) y = cong (attach t) (letters (P.inr y))

    abstract
      exists : T.∥ Chart ∥₁
      exists = Tr.rec T.squash₁ (λ t → T.∣ realize t ∣₁)
        (fst (isConnectedPathP 1 {A = λ i → P₀ (P.push tt i)}
          (isConnectedPath 2 c _ _) (gl north) (gr north)))
