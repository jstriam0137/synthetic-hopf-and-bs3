{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ReflectedPoleGeometryCalculation where

-- The literal constant-coordinate geometry calculation, varying its
-- two gauges and complete Pair face together.  This is ordinary data;
-- no uniqueness of a target path or square is used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path

-- One shared path-algebra calculation for variable and constant coordinates.
opaque
  composition : ∀ {ℓX ℓY} {X : Type ℓX} {Y : Type ℓY}
    (f : X → Y) {a b c : X} {u v w : Y}
    (p : a ≡ b) (q : b ≡ c) (s : a ≡ c) (source : s ≡ p ∙ q)
    (out : f b ≡ u) (out′ : f c ≡ v) (end : f a ≡ w)
    (last : u ≡ w) (delta : u ≡ v) (move : w ≡ v)
    (coordinate : cong f q ∙ out′ ≡ out ∙ delta)
    (backward : cong f p ∙ out ≡ end ∙ sym last)
    (tail : sym last ∙ delta ≡ move)
    → cong f s ∙ out′ ≡ end ∙ move
  composition f p q s source out out′ end last delta move coordinate backward tail =
    cong (λ p → cong f p ∙ out′) source
    ∙ cong (_∙ out′) (congFunct f p q)
    ∙ sym (assoc (cong f p) (cong f q) out′)
    ∙ cong (cong f p ∙_) coordinate
    ∙ assoc (cong f p) out delta
    ∙ cong (_∙ delta) backward
    ∙ sym (assoc end (sym last) delta)
    ∙ cong (end ∙_) tail

module Construction {ℓX ℓY ℓQ} {X : Type ℓX} {Y : Type ℓY} {Q : Type ℓQ}
  (f : X → Y) (arc : Q → Y) {a b : X} {d : Y}
  (v : Q) (c : a ≡ b) (turn : d ≡ arc v) where

  record Data : Type ℓY where
    field
      outgoing : f b ≡ arc v
      incoming : f a ≡ d
      pair : cong f c ∙ outgoing ∙ refl ≡ incoming ∙ turn

  move : arc v ≡ arc v
  move = cong arc (refl ∙ refl)

  module At (s : a ≡ b) (source : s ≡ c ∙ refl) (data′ : Data) where
    open Data data′
    mapped = cong f s
    ending = incoming ∙ turn
    coordinate : refl ∙ outgoing ≡ outgoing ∙ refl
    coordinate = Square→compPath (λ t u → outgoing u)
    undo-last : cong f c ∙ outgoing ≡ ending ∙ refl
    undo-last = sym (compPathr-cancel refl (cong f c ∙ outgoing))
      ∙ cong (_∙ refl) (sym (assoc (cong f c) outgoing refl))
      ∙ cong (_∙ refl) pair

    image : mapped ∙ outgoing ≡ ending ∙ move
    image = composition f c refl s source outgoing outgoing ending refl refl move
      coordinate undo-last (sym (congFunct arc refl refl))

  image : (s : a ≡ b) → s ≡ c ∙ refl → (data′ : Data)
    → cong f s ∙ Data.outgoing data′ ≡ (Data.incoming data′ ∙ turn) ∙ move
  image = At.image

  change : (u w : Data)
    (out : Data.outgoing u ≡ Data.outgoing w)
    (inc : Data.incoming u ≡ Data.incoming w)
    → Data.pair u ∙ cong (_∙ turn) inc
        ≡ cong (λ q → cong f c ∙ q ∙ refl) out ∙ Data.pair w
    → u ≡ w
  change u w out inc face i .Data.outgoing = out i
  change u w out inc face i .Data.incoming = inc i
  change u w out inc face i .Data.pair = compPath→Square (sym face) i

  reading : (s : a ≡ b) (source : s ≡ c ∙ refl)
    (u w : Data)
    (out : Data.outgoing u ≡ Data.outgoing w)
    (inc : Data.incoming u ≡ Data.incoming w)
    (face : Data.pair u ∙ cong (_∙ turn) inc
      ≡ cong (λ q → cong f c ∙ q ∙ refl) out ∙ Data.pair w)
    → image s source u ∙ cong (λ r → (r ∙ turn) ∙ move) inc
      ≡ cong (cong f s ∙_) out ∙ image s source w
  reading s source u w out inc face =
    sym (Square→compPath (λ i j → image s source (change u w out inc face i) j))
