{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.IncomingTargetReader where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.ReflectedBindingCanonical as Binding

open import SyntheticGeometry.BS3.Selected.IncomingTargetReaderForm public using (module Form)

module Canonical {ℓX ℓY ℓQ ℓZ ℓT}
  {X : Type ℓX} {Y : Type ℓY} {Q : Type ℓQ} {Z : Type ℓZ} {T : Type ℓT}
  (f : X → Y) (arc : Q → Y) (g : Y → Z)
  (read : Q → T) (merid : T → Z) (edge : (q : Q) → g (arc q) ≡ merid (read q))
  {a b : X} {d : Y} (v : Q) (c s : a ≡ b) (source : s ≡ c ∙ refl)
  (outgoing : f b ≡ arc v) (incoming : f a ≡ d) (turn : d ≡ arc v)
  (face : cong f c ∙ outgoing ≡ incoming ∙ turn) where

  module B = Binding.Construction f arc g read merid edge v c s source outgoing incoming turn face
  module F = Form f g c s (source ∙ sym (rUnit c)) outgoing incoming turn face (edge v)
    (B.A.prescribed i1) B.A.prescribed

  opaque
    unfolding Form.word
    compare : B.simple ≡ F.word
    compare = refl
