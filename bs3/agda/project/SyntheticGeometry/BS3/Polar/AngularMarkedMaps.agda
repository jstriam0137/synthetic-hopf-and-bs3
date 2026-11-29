{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.AngularMarkedMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.HITs.Join as J
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
open import SyntheticGeometry.BS3.Polar.Base
import SyntheticGeometry.BS3.Polar.EndpointMarks as E
import SyntheticGeometry.BS3.Polar.TwoMarkedCharts as Two
import SyntheticGeometry.BS3.Polar.JoinMaps as Join

module Circle (T : TwoPointSets) (C : Type₀) (v w : C) where
  Maps : Type₀
  Maps = Σ[ m ∈ E.Marks T ] Σ[ f ∈ C ≃ polar-circle (T , m .fst) ]
    ((f .fst v ≡ m .snd .fst) × (f .fst w ≡ m .snd .snd .fst))

  raw : {k : polar-coeff T} (f : C ≃ polar-circle (T , k))
    → polar-halfturn T ∙ f .fst v ≡ f .fst w → Maps
  raw {k} f c = (k , f .fst v , f .fst w , c) , f , refl , refl

  reset : {k : polar-coeff T} (f : C ≃ polar-circle (T , k))
    (n s : polar-circle (T , k)) (c : polar-halfturn T ∙ n ≡ s)
    (p : f .fst v ≡ n) (q : f .fst w ≡ s)
    → raw f (cong (polar-halfturn T ∙_) p ∙ c ∙ sym q)
      ≡ ((k , n , s , c) , f , p , q)
  reset {k} f n s c p q =
    (λ i → (k , f .fst v , f .fst w ,
      sym (doubleCompPath-elim' (cong (polar-halfturn T ∙_) p) c (sym q)) i) ,
      f , refl , refl)
    ∙ (λ i → (k , p i , q i ,
        doubleCompPath-filler (cong (polar-halfturn T ∙_) p) c (sym q) (~ i)) ,
      f , (λ j → p (i ∧ j)) , (λ j → q (i ∧ j)))

  functions : (m : E.Marks T) (f g : C ≃ polar-circle (T , m .fst))
    (h : (x : C) → f .fst x ≡ g .fst x)
    (n : g .fst v ≡ m .snd .fst) (s : g .fst w ≡ m .snd .snd .fst)
    → Path Maps (m , f , h v ∙ n , h w ∙ s) (m , g , n , s)
  functions m f g h n s i = m ,
    Σ≡Prop (λ f → isPropIsEquiv f) {u = f} {v = g} (funExt h) i ,
    compPath-filler' (h v) n (~ i) , compPath-filler' (h w) s (~ i)

  module Sphere {X : Type₀} (cap : X ≃ J.join (T .fst) C)
    (src : Bool → X)
    (positive : cap .fst (src true) ≡ J.inr v)
    (negative : cap .fst (src false) ≡ J.inr w) where
    module M = Two.Marked (λ i → polar-sphere (E.base i)) src E.endpoint

    on-sphere : Maps → M.Maps
    on-sphere (m , f , n , s) = (T , m) ,
      compEquiv cap (Join.map-equiv (idEquiv (T .fst)) f) , λ
      { true → cong (J.join→ (λ t → t) (f .fst)) positive ∙ cong J.inr n
      ; false → cong (J.join→ (λ t → t) (f .fst)) negative ∙ cong J.inr s
      }
