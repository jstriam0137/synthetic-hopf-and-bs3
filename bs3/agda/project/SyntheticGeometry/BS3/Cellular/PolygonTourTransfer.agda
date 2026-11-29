{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.PolygonTourTransfer where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
open import Cubical.HITs.S1.Base using (S¹; base; loop)
import Cubical.HITs.S1.Properties as Circle
import Cubical.HITs.PropositionalTruncation as PT
open import SyntheticGeometry.BS3.Cellular.GraphTour using (erase-terminal)

MereTour : (Sign C : Type) (a : C → C) → ((s : Sign) (y : C) → y ≡ a y) → Type
MereTour Sign C a walk = PT.∥ Σ[ y ∈ C ] Σ[ labels ∈ (Bool ≃ Sign) ]
  isEquiv (Circle.rec y (walk (fst labels true) y ∙ sym (walk (fst labels false) y))) ∥₁

module Transfer {Sign G C : Type} (e : G ≃ C) (r : G → G) (a : C → C)
  (boundary : (x : G) → fst e (r x) ≡ a (fst e x))
  (walk : (s : Sign) (x : G) → x ≡ r x)
  (actual : (s : Sign) (y : C) → y ≡ a y)
  (beta : (s : Sign) (x : G) → actual s (fst e x) ≡ cong (fst e) (walk s x) ∙ boundary x) where
  loop-comparison : (x : G) (labels : Bool ≃ Sign)
    → actual (fst labels true) (fst e x) ∙ sym (actual (fst labels false) (fst e x))
      ≡ cong (fst e) (walk (fst labels true) x ∙ sym (walk (fst labels false) x))
  loop-comparison x labels = cong₂ _∙_ (beta (fst labels true) x) (cong sym (beta (fst labels false) x))
    ∙ erase-terminal (cong (fst e) (walk (fst labels true) x))
      (cong (fst e) (walk (fst labels false) x)) (boundary x)
    ∙ sym (cong-∙ (fst e) (walk (fst labels true) x) (sym (walk (fst labels false) x)))
  map-comparison : (x : G) (labels : Bool ≃ Sign) (z : S¹)
    → Circle.rec (fst e x)
        (actual (fst labels true) (fst e x) ∙ sym (actual (fst labels false) (fst e x))) z
      ≡ fst e (Circle.rec x (walk (fst labels true) x ∙ sym (walk (fst labels false) x)) z)
  map-comparison x labels base = refl
  map-comparison x labels (loop i) j = loop-comparison x labels j i
  transfer : MereTour Sign G r walk → MereTour Sign C a actual
  transfer = PT.map λ { (x , labels , p) → fst e x , labels ,
    subst isEquiv (sym (funExt (map-comparison x labels)))
      (snd (compEquiv (Circle.rec x (walk (fst labels true) x ∙ sym (walk (fst labels false) x)) , p) e)) }
