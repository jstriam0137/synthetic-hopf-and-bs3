{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Octahedral.ChamberSpikes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open import Cubical.Data.Sigma
import Cubical.HITs.S1 as C
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Loopspace using (Ω)
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.BoundaryCochains as BC
import SyntheticGeometry.Cellular.CirclePairing as CP
import SyntheticGeometry.Cellular.ChamberSlides as CS
import SyntheticGeometry.Cellular.ChamberCollection as CC
import SyntheticGeometry.Octahedral.NumericPresentation as N
import SyntheticGeometry.Octahedral.ChamberDual as D
import SyntheticGeometry.BS3.Cellular.ConeCells as Cells

private
  variable
    ℓ : Level

module Maps (Y : Pointed ℓ) where
  module Boundary = BC.Normal (F.boundary-map N.presentation) fst Y
  module Graph = Cells.MappingOut N.presentation (typ (Ω Y))
  module Slides = D.Shape.Calculus D.triangle-discrete D.edge-discrete Y
  open Slides using (Weight; Faces; put; zero-faces; orient)

  bare : (N.Triangle → typ (Ω (Ω Y))) → N.NumericCone → typ Y
  bare n = Boundary.cocycle (λ { (t , theta) → CP.wave (n t) theta })
  realize : Faces → N.NumericCone → typ Y
  realize n = bare (λ t → n t C.base)
  graph-field : (N.Edge → typ (Ω (Ω Y))) → F.Graph N.presentation → typ (Ω Y)
  graph-field m = Graph.graph-decode ((λ _ → refl) , m)
  differential : (N.Edge → typ (Ω (Ω Y))) → N.Triangle → typ (Ω (Ω Y))
  differential m t = (m (N.first t) ∙ m (N.last t)) ∙ sym (m (N.long t))

  boundary-value : (m : N.Edge → typ (Ω (Ω Y))) (t : N.Triangle) (theta : C.S¹)
    → graph-field m (F.boundary-map N.presentation (t , theta)) ≡ CP.wave (differential m t) theta
  boundary-value m t = CP.wave-from-generator _ (differential m t) refl
    (sym (rUnit _) ∙ Graph.map-word (graph-field m) t
      ∙ Cells.triangle-word-normalizes (m (N.first t)) (m (N.last t)) (m (N.long t))
      ∙ lUnit (differential m t))

  add-boundary : (m : N.Edge → typ (Ω (Ω Y))) (n : N.Triangle → typ (Ω (Ω Y)))
    → bare (λ t → differential m t ∙ n t) ≡ bare n
  add-boundary m n = Boundary.gauge-path _ _
    (graph-field m , (λ _ → refl) , λ { (t , theta) → sym (rUnit _)
      ∙ CP.wave-sum (differential m t) (n t) theta
      ∙ cong (_∙ CP.wave (n t) theta) (sym (boundary-value m t theta)) })

  shift-pair : (u v : N.Triangle) (p : D.Shape.Pair u v) (w : Weight) (n : Faces)
    → realize (put u w n) ≡ realize (put v w n)
  shift-pair u v p w n = cong realize (Slides.slide u v p w n)
    ∙ add-boundary (λ e → Slides.mark-edge u v p w e C.base) (λ t → put v w n t C.base)

  shift-walk : (u v : N.Triangle) → D.Shape.Walk v u → (w : Weight) (n : Faces)
    → realize (put u w n) ≡ realize (put v w n)
  shift-walk u .u D.Shape.stay w n = refl
  shift-walk u v (D.Shape.next {b = b} p rest) w n =
    shift-pair u b p w n ∙ shift-walk b v rest w n

  select : N.Triangle → typ (Ω (Ω Y)) → N.Triangle → typ (Ω (Ω Y))
  select f u t = if CC.test D.triangle-discrete f t then u else refl
  spike : N.Triangle → typ (Ω (Ω Y)) → N.NumericCone → typ Y
  spike f u = bare (select f u)

  single-spike : (f : N.Triangle) (u : typ (Ω (Ω Y)))
    → realize (put f (λ _ → u) zero-faces) ≡ spike f (orient (D.positive f) u)
  single-spike f u = cong bare (funExt λ t → reduce (CC.test D.triangle-discrete f t))
    where
    reduce : (b : Bool) → (if b then orient (D.positive f) u ∙ refl else refl)
      ≡ (if b then orient (D.positive f) u else refl)
    reduce true = sym (rUnit _)
    reduce false = refl

  parity : (f : N.Triangle) (u : typ (Ω (Ω Y)))
    → spike f u ≡ spike N.T-t00001 (orient (D.positive f) u)
  parity f u = cong (spike f) (sym (Slides.orient-involution (D.positive f) u))
    ∙ sym (single-spike f (orient (D.positive f) u))
    ∙ shift-walk f N.T-t00001 (D.tree f) (λ _ → orient (D.positive f) u) zero-faces
    ∙ single-spike N.T-t00001 (orient (D.positive f) u)

  positive-root : (f : N.Triangle) → D.positive f ≡ true → (u : typ (Ω (Ω Y)))
    → spike f u ≡ spike N.T-t00001 u
  positive-root f positive u = parity f u ∙ cong (λ b → spike N.T-t00001 (orient b u)) positive
