{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopFrame where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed using (Pointed; typ; pt; _≃∙_)
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Foundations.GroupoidLaws using (rCancel; symDistr)
open import Cubical.Foundations.Transport using (substInPathsL)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.Susp as S
import MarkedPlane as H

module On {ℓ ℓB : Level} (X : Pointed ℓ) (B : Pointed ℓB)
  (e : X ≃∙ Ω B)
  (m : typ X → typ X → typ X)
  (l : (x : typ X) → m (pt X) x ≡ x)
  (r : (x : typ X) → m x (pt X) ≡ x)
  (c : isConnected 2 (typ X))
  (law : (x y : typ X) → fst (fst e) (m x y) ≡ fst (fst e) x ∙ fst (fst e) y) where

  module G = H.On X B e m l r c law
  open G.CellData using (module C; module M)
  module A = G.A
  E = fst e
  U = typ X
  o = pt X
  read = C.read
  F = M.H.Family

  -- The chosen chart is simply right division of paths. Its inverse
  -- acts by concatenating a loop on the left of the current path.
  coordinate : (b : S.Susp U) (x : F b) → F b ≃ U
  coordinate b x = compEquiv (C.fiber-coordinate b)
    (compEquiv (compPathrEquiv (sym (read b x))) (invEquiv E))

  frame : (b : S.Susp U) (x : F b) → U ≃ F b
  frame b x = invEquiv (coordinate b x)

  acts : (b : S.Susp U) (x : F b) (u : U) →
    read b (fst (frame b x) u) ≡ fst E u ∙ read b x
  acts b x u = secEq (C.fiber-coordinate b) (fst E u ∙ read b x)

  private
    module Actual = A.Extension C.extension C.fiber-coordinate (invEquiv E)
    raw = Actual.contraction-chart

    divide : (b : S.Susp U) (x y : F b) → fst (raw b x) y ≡ fst (coordinate b x) y
    divide b x y =
      cong (invEq E) (substInPathsL (sym (read b x)) (read b y))

    based : (b : S.Susp U) (x : F b) → fst (coordinate b x) x ≡ o
    based b x = cong (invEq E) (rCancel (read b x) ∙ sym (snd e)) ∙ retEq E o

    forget-normalization : (x y : U) → x ≡ o → invEq (C.H.left x) y ≡ y
    forget-normalization x y p =
      cong (λ z → invEq (C.H.left z) y) p
      ∙ cong (invEq (C.H.left o)) (sym (l y)) ∙ retEq (C.H.left o) y

  abstract
    coordinate-path : (b : S.Susp U) (x : F b) →
      fst (C.plane-charts b x) ≡ coordinate b x
    coordinate-path b x = equivEq (funExt λ y →
      forget-normalization (fst (raw b x) x) (fst (raw b x) y)
        (divide b x x ∙ based b x) ∙ divide b x y)

    frame-path : (b : S.Susp U) (x : F b) →
      A.FromCharts.frame M.plane-charts b x ≡ frame b x
    frame-path b x = cong invEquiv
      (cong (λ charts → fst (charts b x)) G.chart-path ∙ coordinate-path b x)

  -- Lift the comparison of the underlying equivalences to pointed charts.
  -- The derived associator only evaluates the first components.
  charts : A.Charts
  charts b x .fst = coordinate b x
  charts b x .snd = subst (λ q → fst q x ≡ o) (coordinate-path b x) (snd (C.plane-charts b x))

  abstract
    chart-path : M.plane-charts ≡ charts
    chart-path = G.chart-path ∙ funExt λ b → funExt λ x → λ i →
      coordinate-path b x i ,
      subst-filler (λ q → fst q x ≡ o) (coordinate-path b x) (snd (C.plane-charts b x)) i

    associator-path : M.plane-associator ≡ A.FromCharts.associator charts
    associator-path = cong A.FromCharts.associator chart-path

  module Derived = A.FromCharts charts

  -- On each pole the frame is right multiplication by the reciprocal.
  -- These two endpoint formulas are identical by computation.
  pole : (x u : U) → fst (frame S.north x) u ≡ invEq E (fst E x ∙ sym (fst E u))
  pole x u = cong (invEq E) (symDistr (fst E u) (sym (fst E x)))
