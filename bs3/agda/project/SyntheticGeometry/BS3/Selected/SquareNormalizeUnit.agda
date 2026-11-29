{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SquareNormalizeUnit where

-- The pole normalizer removes three right units and retains the incoming
-- one.  This computes that exact partial unit path, without replacing
-- the library's transport, compose-change, or rUnit witnesses.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as E
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as F
import SyntheticGeometry.BS3.Selected.SubstCompositeUnits as Unit

private
  variable ℓ : Level

  module Stage {A B C D W : Type ℓ} (pack : A → B → C → D → W)
    (a₀ : A) (b₀ : B) (c₀ : C) (d₀ : D) where

    Goal : {a₁ : A} {b₁ : B} {c₁ : C} {d₁ : D}
      → a₀ ≡ a₁ → b₀ ≡ b₁ → c₀ ≡ c₁ → d₀ ≡ d₁ → Type ℓ
    Goal {a₁} {b₁} {c₁} {d₁} a b c d =
      (λ i → pack (a i) (b i) c₀ d₀)
        ∙ (λ i → pack a₁ b₁ (c i) d₀)
      ≡ (λ i → pack (a i) (b i) (c i) (d i))
        ∙ (λ i → pack a₁ b₁ c₁ (d (~ i)))

    after-c : {d₁ : D} (d : d₀ ≡ d₁) → Goal refl refl refl d
    after-c = J (λ d₁ d → Goal refl refl refl d) refl

    after-b : {c₁ : C} (c : c₀ ≡ c₁)
      {d₁ : D} (d : d₀ ≡ d₁) → Goal refl refl c d
    after-b = J (λ c₁ c → {d₁ : D} (d : d₀ ≡ d₁) → Goal refl refl c d) after-c

    after-a : {b₁ : B} (b : b₀ ≡ b₁)
      {c₁ : C} (c : c₀ ≡ c₁) {d₁ : D} (d : d₀ ≡ d₁) → Goal refl b c d
    after-a = J (λ b₁ b → {c₁ : C} (c : c₀ ≡ c₁)
      {d₁ : D} (d : d₀ ≡ d₁) → Goal refl b c d) after-b

    proof : {a₁ : A} (a : a₀ ≡ a₁) {b₁ : B} (b : b₀ ≡ b₁)
      {c₁ : C} (c : c₀ ≡ c₁) {d₁ : D} (d : d₀ ≡ d₁) → Goal a b c d
    proof = J (λ a₁ a → {b₁ : B} (b : b₀ ≡ b₁)
      {c₁ : C} (c : c₀ ≡ c₁) {d₁ : D} (d : d₀ ≡ d₁) → Goal a b c d) after-a

module At {Y : Type ℓ} {n s : Y} {p q r t p′ q′ r′ t′ : n ≡ s}
  (a : p ≡ p′) (b : q ≡ q′) (c : r ≡ r′) (d : t ≡ t′)
  (cell : R.Oriented p q r t) where

  private
    source : F.Frame n s
    source = F.quad p q r t
    target : F.Frame n s
    target = F.quad p′ q′ r′ t′
    pack : p ≡ p′ → q ≡ q′ → r ≡ r′ → t ≡ t′ → source ≡ target
    pack a b c d i = F.quad (a i) (b i) (c i) (d i)
    gauges : source ≡ target
    gauges = pack a b c d
    target-loop : target ≡ target
    target-loop = refl
    adjust : source ≡ target → F.Fill target
    adjust h = F.change h cell

    first : pack (a ∙ refl) (b ∙ refl) (c ∙ refl) (d ∙ refl)
      ≡ pack a b (c ∙ refl) (d ∙ refl)
    first i = pack (rUnit a (~ i)) (rUnit b (~ i)) (c ∙ refl) (d ∙ refl)
    second : pack a b (c ∙ refl) (d ∙ refl) ≡ pack a b c (d ∙ refl)
    second i = pack a b (rUnit c (~ i)) (d ∙ refl)
    drop : pack (a ∙ refl) (b ∙ refl) (c ∙ refl) (d ∙ refl) ≡ gauges
    drop i = pack (rUnit a (~ i)) (rUnit b (~ i)) (rUnit c (~ i)) (rUnit d (~ i))
    add : gauges ≡ pack a b c (d ∙ refl)
    add i = pack a b c (rUnit d i)

    staged : first ∙ second ≡ drop ∙ add
    staged = Stage.proof pack (a ∙ refl) (b ∙ refl) (c ∙ refl) (d ∙ refl)
      (sym (rUnit a)) (sym (rUnit b)) (sym (rUnit c)) (sym (rUnit d))

    steps : cong adjust first ∙ cong adjust second
      ≡ cong adjust drop ∙ cong adjust add
    steps = sym (congFunct adjust first second)
      ∙ cong (cong adjust) staged
      ∙ congFunct adjust drop add

    composite : F.change target-loop (F.change gauges cell)
      ≡ F.change (gauges ∙ target-loop) cell
    composite = F.compose-change gauges target-loop cell
    erase : composite ∙ cong adjust drop ≡ transportRefl (F.change gauges cell)
    erase = cong (composite ∙_) (sym (Unit.right F.Fill gauges cell))
      ∙ compPathl-cancel composite (transportRefl (F.change gauges cell))

  partial-right :
    E.extend-two a b c d refl refl cell
      ∙ (λ i → E.change a b (rUnit c (~ i)) (d ∙ refl) cell)
    ≡ transportRefl (E.change a b c d cell)
      ∙ (λ i → E.change a b c (rUnit d i) cell)
  partial-right = sym (assoc composite (cong adjust first) (cong adjust second))
    ∙ cong (composite ∙_) steps
    ∙ assoc composite (cong adjust drop) (cong adjust add)
    ∙ cong (_∙ cong adjust add) erase
