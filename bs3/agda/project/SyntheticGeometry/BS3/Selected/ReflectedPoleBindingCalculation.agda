{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ReflectedPoleBindingCalculation where

-- The literal read2/meridian binding at a pole, as a function of the
-- complete geometry datum and the retained label comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
import SyntheticGeometry.BS3.Selected.ReflectedPoleGeometryCalculation as Geometry

private
  variable ℓ : Level
  join-tail : {X : Type ℓ} {a b c d e f : X}
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : d ≡ e) (t : e ≡ f)
    → p ∙ ((q ∙ r ∙ s) ∙ t) ≡ (p ∙ q) ∙ r ∙ (s ∙ t)
  join-tail p q r s t = cong (p ∙_) (sym (assoc q (r ∙ s) t))
    ∙ cong (λ u → p ∙ q ∙ u) (sym (assoc r s t))
    ∙ assoc p q (r ∙ s ∙ t)

module Construction {ℓX ℓY ℓQ ℓZ ℓT}
  {X : Type ℓX} {Y : Type ℓY} {Q : Type ℓQ} {Z : Type ℓZ} {T : Type ℓT}
  (f : X → Y) (arc : Q → Y) (g : Y → Z)
  (read : Q → T) (merid : T → Z)
  (edge : (q : Q) → g (arc q) ≡ merid (read q))
  {a b : X} {d : Y} (v : Q) (c : a ≡ b) (turn : d ≡ arc v) where

  module C = Geometry.Construction f arc v c turn
  eta : v ≡ v
  eta = refl ∙ refl
  tail : merid (read v) ≡ merid (read v)
  tail = cong merid (refl ∙ refl)
  end-tail : merid (read v) ≡ merid (read v)
  end-tail = cong merid ((refl ∙ refl) ∙ refl)
  Labels = cong read eta ∙ refl ∙ refl ≡ (refl ∙ refl) ∙ refl
  canonical : Labels
  canonical = cong (λ p → p ∙ refl ∙ refl)
      (congFunct read (refl {x = v}) refl ∙ sym (rUnit refl))
    ∙ assoc refl refl refl

  input : (s : a ≡ b) → C.Data → g (f a) ≡ merid (read v)
  input s data′ = cong g (cong f s)
    ∙ ((cong g (C.Data.outgoing data′) ∙ edge v ∙ refl) ∙ refl)
  output : C.Data → g (f a) ≡ merid (read v)
  output data′ = cong g (C.Data.incoming data′ ∙ turn) ∙ edge v ∙ end-tail

  module At (s : a ≡ b) (source : s ≡ c ∙ refl) (data′ : C.Data)
    (label : Labels) where
    mapped = cong f s
    outgoing = C.Data.outgoing data′
    ending = C.Data.incoming data′ ∙ turn
    move = cong arc eta

    edge-natural : cong g move ∙ edge v
      ≡ edge v ∙ cong merid (cong read eta)
    edge-natural = Square→compPath (λ t u → edge (eta t) u)

    source-reading : input s data′
      ≡ cong g (mapped ∙ outgoing) ∙ edge v ∙ tail
    source-reading = join-tail (cong g mapped) (cong g outgoing) (edge v) refl refl
      ∙ cong (λ p → p ∙ edge v ∙ (refl ∙ refl))
        (sym (congFunct g mapped outgoing))
      ∙ cong (λ p → cong g (mapped ∙ outgoing) ∙ edge v ∙ p)
        (sym (congFunct merid refl refl))

    native-reading : cong g (ending ∙ move) ∙ edge v ∙ tail ≡ output data′
    native-reading = cong (λ p → p ∙ edge v ∙ tail) (congFunct g ending move)
      ∙ sym (assoc (cong g ending) (cong g move) (edge v ∙ tail))
      ∙ cong (cong g ending ∙_) (assoc (cong g move) (edge v) tail)
      ∙ cong (λ p → cong g ending ∙ p ∙ tail) edge-natural
      ∙ cong (cong g ending ∙_) (sym (assoc (edge v) (cong merid (cong read eta)) tail))
      ∙ cong (λ p → cong g ending ∙ edge v ∙ p)
        (sym (congFunct merid (cong read eta) (refl ∙ refl)))
      ∙ cong (λ p → cong g ending ∙ edge v ∙ cong merid p) label

    image : input s data′ ≡ output data′
    image = source-reading
      ∙ cong (λ p → cong g p ∙ edge v ∙ tail) (C.image s source data′)
      ∙ native-reading

    image-with : mapped ∙ outgoing ≡ ending ∙ move
      → input s data′ ≡ output data′
    image-with geometry = source-reading
      ∙ cong (λ p → cong g p ∙ edge v ∙ tail) geometry
      ∙ native-reading

    image-exact : image-with (C.image s source data′) ≡ image
    image-exact = refl

  image : (s : a ≡ b) → s ≡ c ∙ refl → (data′ : C.Data)
    → Labels → input s data′ ≡ output data′
  image = At.image

  reading : (s : a ≡ b) (source : s ≡ c ∙ refl)
    {u w : C.Data} (complete : u ≡ w) (label : Labels)
    → image s source u label ∙ cong output complete
      ≡ cong (input s) complete ∙ image s source w label
  reading s source complete label =
    sym (Square→compPath (λ i j → image s source (complete i) label j))
