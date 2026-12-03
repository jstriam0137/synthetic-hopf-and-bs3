{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.UniversalProjectiveWordReadback where

-- A class on any projective test space classifies a pullback on
-- ordinary cohomology. Degree-varying additive observations read the
-- universal limited Steenrod word by the corresponding Cartan squares.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels using (isSetΣ)
open import Cubical.Data.Nat using (ℕ; _+_; isSetℕ; module PlusBis)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (isSetGroupHom; compGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr; coHomHom)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word; Admissible; excess)
import HopfInvariantOne.SteenrodSource.AdmissibleEvaluation as E
import HopfInvariantOne.SteenrodSource.CohomologyCartan as Cartan
import HopfInvariantOne.SteenrodSource.TotalSquares as Total
open import HopfInvariantOne.SteenrodSource.SqExtended using (square-output-degree)
import HopfInvariantOne.Algebra.ProjectiveCartanFunctionals as F
open import Cubical.Data.Bool using (Bool)

module At (X : Type₀) where
  module C = E.Construction X
  module Q = F.At X using (Coordinates; square; cast)
  private module Cart = Cartan.Construction X using (SqH⁺-bounded)
  observe : Q.Coordinates → C.Class → Bool
  observe ρ (d , u) = ρ d .fst u
  reader : Q.Coordinates → Word → Q.Coordinates
  reader ρ [] = ρ
  reader ρ (i ∷ w) = reader (Q.square ρ i) w
  private
    single : ∀ ρ (d i : ℕ) (u : coHom d ℤ/2 X) → i ≤ d →
      observe ρ (C.apply-square i (d , u)) ≡ observe (Q.square ρ i) (d , u)
    single ρ d i u le = cong (ρ _ .fst) (C.T.unstable-below d i le u)
      ∙ sym (Q.cast ρ (square-output-degree d i) _) ∙ cong (ρ _ .fst) (sym (Cart.SqH⁺-bounded d i le u))
  limited : ∀ ρ n (u : coHom n ℤ/2 X) w → Admissible w → excess w ≤ n →
    observe ρ (C.homogeneous-word w (n , u)) ≡ observe (reader ρ w) (n , u)
  limited ρ n u [] ad fits = refl
  limited ρ n u (a ∷ w) ad fits = single ρ (v .fst) a (v .snd)
    (subst (a ≤_) (sym (C.word-degree w (n , u))) le) ∙ limited (Q.square ρ a) n u w (ad .snd .snd) (E.tail-range n a w ad le)
    where
    v = C.homogeneous-word w (n , u)
    le = E.head-range n a w ad fits

  module Test (n : ℕ) where
    module U = E.Universal n using (Space; fundamental; generator; module C)
    pull : (u : coHom n ℤ/2 X) (d : ℕ) → AbGroupHom (coHomGr d ℤ/2 U.Space) (coHomGr d ℤ/2 X)
    pull u d = ST.rec isSetGroupHom (coHomHom {G = ℤ/2} d) u
    graded : coHom n ℤ/2 X → U.C.Class → C.Class
    graded u (d , w) = d , pull u d .fst w
    private
      is-set : isSet C.Class
      is-set = isSetΣ isSetℕ (λ _ → ST.squash₂)
      step : ∀ (f : X → U.Space) a (v : U.C.Class) → graded ST.∣ f ∣₂ (U.C.apply-square a v) ≡ C.apply-square a (graded ST.∣ f ∣₂ v)
      step f a (d , c) = cong ((a PlusBis.+' d) ,_) (Total.Naturality.Maps.Bounds.natural f d a c)
      natural : ∀ (f : X → U.Space) w v → graded ST.∣ f ∣₂ (U.C.homogeneous-word w v) ≡ C.homogeneous-word w (graded ST.∣ f ∣₂ v)
      natural f [] v = refl
      natural f (a ∷ w) v = step f a (U.C.homogeneous-word w v) ∙ cong (C.apply-square a) (natural f w v)
    on-generator : (u : coHom n ℤ/2 X) (w : Word) → graded u (U.generator w) ≡ C.homogeneous-word w (n , u)
    on-generator u w = ST.elim {B = λ z → graded z (U.generator w) ≡ C.homogeneous-word w (n , z)}
      (λ _ → isProp→isSet (is-set _ _)) (λ f → natural f w (n , U.fundamental)) u
    coordinates : (u : coHom n ℤ/2 X) → Q.Coordinates → F.At.Coordinates U.Space
    coordinates u ρ d = compGroupHom (pull u d) (ρ d)
    read-word : ∀ u ρ w → Admissible w → excess w ≤ n →
      (coordinates u ρ (U.generator w .fst) .fst (U.generator w .snd)) ≡ observe (reader ρ w) (n , u)
    read-word u ρ w ad fits = cong (observe ρ) (on-generator u w) ∙ limited ρ n u w ad fits
