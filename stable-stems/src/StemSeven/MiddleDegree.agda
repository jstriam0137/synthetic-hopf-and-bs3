{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MiddleDegree where

-- Apply the common order calculation at the two middle pairs
-- of cells. The extensions are taken over just one more cell.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
import SyntheticGeometry.Cellular.HomotopyDimension as D
open import StemSeven.CellCollapse using (collapse)
open import StemSeven.CellChain using (Chain)
import StemSeven.CellChain as Cells
open import StemSeven.MooreJamesCell using (R)
open import StemSeven.MooreJamesMiddle
open import StemSeven.MiddleOrder public using (Degree; Divides)
import StemSeven.MiddleOrder as Order

private
  point : (n : ℕ) → D.Dimension ℓ-zero n Unit
  point 0 = D.unit
  point (suc n) = D.weaken (point n)

  attach : (n : ℕ) {X : Type₀} (a : S₊ n → X) →
    D.Dimension ℓ-zero n X → D.Dimension ℓ-zero (suc n) (P.cofib a)
  attach n a d = D.pushout n (λ _ → tt) a (D.sphere n) (point (suc n)) (D.weaken d)

  step : (n : ℕ) {X : Type₀} (a : S₊ n → X) (f : P.cofib a → R) →
    isConnectedFun (suc (suc n)) f → isConnectedFun (suc n) (λ x → f (P.inr x))
  step n a f c = isConnectedComp f _ (suc n) (isConnectedFunSubtr (suc n) 1 f c)
    (inrConnected (suc n) (λ _ → tt) a (isConnected→isConnectedFun (suc n) (sphereConnected n)))

module On (t : Chain R)
  (r₆ : P.cofib (Chain.a₆ t) → S₊ 6)
  (e₆ : (x : P.cofib (Chain.a₅ t)) → r₆ (P.inr x) ≡ collapse x)
  (r₈ : P.cofib (Chain.a₈ t) → S₊ 8)
  (e₈ : (x : P.cofib (Chain.a₇ t)) → r₈ (P.inr x) ≡ collapse x) where
  open Cells.On t
  u : S₊ 5 → S₊ 5
  u = collapse ∘ a₅
  v : S₊ 7 → S₊ 7
  v = collapse ∘ a₇

  private
    read₉ : P.cofib a₈ → R
    read₉ x = link (P.inr x)
    read₈ : P.cofib a₇ → R
    read₈ x = read₉ (P.inr x)
    read₇ : P.cofib a₆ → R
    read₇ x = read₈ (P.inr x)

    abstract
      c₉ : isConnectedFun 10 read₉
      c₉ = step 9 a₉ link (step 10 a₁₀ read connected)
      c₇ : isConnectedFun 8 read₇
      c₇ = step 7 a₇ read₈ (step 8 a₈ read₉ c₉)

      d₄ : D.Dimension ℓ-zero 4 X₄
      d₄ = attach 3 a₃ (D.sphere 3)
      d₅ : D.Dimension ℓ-zero 5 (P.cofib a₄)
      d₅ = attach 4 a₄ d₄
      d₆ : D.Dimension ℓ-zero 6 (P.cofib a₅)
      d₆ = attach 5 a₅ d₅
      d₇ : D.Dimension ℓ-zero 7 (P.cofib a₆)
      d₇ = attach 6 a₆ d₆

    module Three = Order.On 3 a₄ d₄ a₅ d₅ a₆ r₆ e₆ read₇ c₇ 1 equivalence₃ annihilate₃
    module Four = Order.On 5 a₆ d₆ a₇ d₇ a₈ r₈ e₈ read₉ c₉ 2 equivalence₄ annihilate₄

  degree₃ : T.∥ Σ[ p ∈ u (ptSn 5) ≡ ptSn 5 ] Degree 4 (u , p) 3 ∥₁
  degree₃ = Three.pointed

  degree₄ : T.∥ Σ[ p ∈ v (ptSn 7) ≡ ptSn 7 ] Degree 6 (v , p) 4 ∥₁
  degree₄ = Four.pointed

  divides₄ : T.∥ Σ[ p ∈ v (ptSn 7) ≡ ptSn 7 ] Divides 6 (v , p) 4 ∥₁
  divides₄ = T.rec T.squash₁ (λ { (p , _) → T.map (p ,_) (Four.divides p) }) degree₄

  based₃ : (p : u (ptSn 5) ≡ ptSn 5) → T.∥ Degree 4 (u , p) 3 ∥₁
  based₃ = Three.degree

  based₄ : (p : v (ptSn 7) ≡ ptSn 7) → T.∥ Degree 6 (v , p) 4 ∥₁
  based₄ = Four.degree
