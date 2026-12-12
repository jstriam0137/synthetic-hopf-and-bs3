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

-- One calculation for arbitrary labels, specialized at the poles below.
module Reading {ℓY ℓZ ℓQ ℓT}
  {Y : Type ℓY} {Z : Type ℓZ} {Q : Type ℓQ} {T : Type ℓT}
  (g : Y → Z) (arc : Q → Y) (read : Q → T) (merid : T → Z)
  (edge : (q : Q) → g (arc q) ≡ merid (read q))
  {a b : Y} (v w : Q) (eta : v ≡ w)
  (mapped : a ≡ b) (outgoing : b ≡ arc w) (ending : a ≡ arc v)
  {t u : T} (cal : read w ≡ t) (reflection : t ≡ u) (native : read v ≡ u) where

  move = cong arc eta
  tail = cong merid (cal ∙ reflection)
  Labels = cong read eta ∙ cal ∙ reflection ≡ native
  input = cong g mapped
    ∙ ((cong g outgoing ∙ edge w ∙ cong merid cal) ∙ cong merid reflection)
  output = cong g ending ∙ edge v ∙ cong merid native

  edge-natural : cong g move ∙ edge w ≡ edge v ∙ cong merid (cong read eta)
  edge-natural = Square→compPath (λ t u → edge (eta t) u)

  source-reading : input ≡ cong g (mapped ∙ outgoing) ∙ edge w ∙ tail
  source-reading = join-tail (cong g mapped) (cong g outgoing) (edge w)
      (cong merid cal) (cong merid reflection)
    ∙ cong (λ p → p ∙ edge w ∙ (cong merid cal ∙ cong merid reflection))
      (sym (congFunct g mapped outgoing))
    ∙ cong (λ p → cong g (mapped ∙ outgoing) ∙ edge w ∙ p)
      (sym (congFunct merid cal reflection))

  native-reading : Labels
    → cong g (ending ∙ move) ∙ edge w ∙ tail ≡ output
  native-reading label = cong (λ p → p ∙ edge w ∙ tail) (congFunct g ending move)
    ∙ sym (assoc (cong g ending) (cong g move) (edge w ∙ tail))
    ∙ cong (cong g ending ∙_) (assoc (cong g move) (edge w) tail)
    ∙ cong (λ p → cong g ending ∙ p ∙ tail) edge-natural
    ∙ cong (cong g ending ∙_)
      (sym (assoc (edge v) (cong merid (cong read eta)) tail))
    ∙ cong (λ p → cong g ending ∙ edge v ∙ p)
      (sym (congFunct merid (cong read eta) (cal ∙ reflection)))
    ∙ cong (λ p → cong g ending ∙ edge v ∙ cong merid p) label

  opaque
    image-with : mapped ∙ outgoing ≡ ending ∙ move → Labels → input ≡ output
    image-with geometry label = source-reading
      ∙ cong (λ p → cong g p ∙ edge w ∙ tail) geometry
      ∙ native-reading label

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

    private
      module R = Reading g arc read merid edge v v eta mapped outgoing ending
        refl refl ((refl ∙ refl) ∙ refl)

    edge-natural : cong g move ∙ edge v
      ≡ edge v ∙ cong merid (cong read eta)
    edge-natural = R.edge-natural
    source-reading : input s data′
      ≡ cong g (mapped ∙ outgoing) ∙ edge v ∙ tail
    source-reading = R.source-reading
    native-reading : cong g (ending ∙ move) ∙ edge v ∙ tail ≡ output data′
    native-reading = R.native-reading label

    image-with : mapped ∙ outgoing ≡ ending ∙ move
      → input s data′ ≡ output data′
    image-with geometry = R.image-with geometry label
    image : input s data′ ≡ output data′
    image = image-with (C.image s source data′)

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
