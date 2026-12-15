{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LowMooreChange where

-- Changing the degree from four to eight preserves the bottom cell
-- and doubles the top. Consequently it kills the residual ambiguity
-- in extending η₃ over the suspension of the Moore extension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π'; π'Gr≅πGr; GrIso-πΩ-π)
open import Cubical.Algebra.Group.Exact using (ker∈im)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupEquiv; compGroupIso; GroupIso→GroupEquiv; invGroupIso)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HopfInvariantOne.Geometry.CofiberCounit using (cofiber-map∙; connecting-natural∙)
import Puppe
import LowMoore
open import LowMooreAdjoint

private
  module A = LowMoore.Space 4 8
  module B = LowMoore.Space 4 4
  module D = LowMoore.Space 4 2
  module I = D.Into (S₊∙ 5)
  V = π'Gr 4 (S₊∙ 5)
  Y = S₊∙ 3
  W = Ω (Ω Y)
  module T = D.Into W
  G = π'Gr 5 W
  module L = Puppe.Loops (Ω Y)
  module P = L.Sequence B.degree

  abstract
    diagram : PT.∥ A.degree ≡ B.degree ∘∙ D.degree ∥₁
    diagram = Iso.fun ST.PathIdTrunc₀Iso (A.mark
      ∙ multiply V ∣ idfun∙ (S₊∙ 5) ∣₂ 2 4
      ∙ cong (pos 2 ℤ[ V ]·_) (sym B.mark) ∙ sym (I.action B.degree))

record Change : Type₀ where
  field
    reduce : A.M →∙ B.M
    bottom : s reduce ∘∙ s A.bottom ≡ s B.bottom
    top : B.top ∘∙ reduce ≡ s D.degree ∘∙ A.top

private
  make : A.degree ≡ B.degree ∘∙ D.degree → Change
  make e = record
    { reduce = f
    ; bottom = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , sym (rUnit refl))
    ; top = connecting-natural∙ (fst A.degree) (fst B.degree) (fst D.degree) (idfun _) square }
    where
    square : (x : S₊ 5) → fst A.degree x ≡ fst B.degree (fst D.degree x)
    square x i = fst (e i) x
    f = cofiber-map∙ (fst A.degree) (fst B.degree) (fst D.degree) (idfun _) square

change : PT.∥ Change ∥₁
change = PT.map make diagram

module Given (eight-three : GroupEquiv (ℤGroup/ 2) (π'Gr 7 Y)) where
  private
    e : GroupEquiv (ℤGroup/ 2) G
    e = compGroupEquiv eight-three (GroupIso→GroupEquiv
      (compGroupIso (π'Gr≅πGr 7 Y)
        (compGroupIso (invGroupIso (GrIso-πΩ-π {A = Y} 6))
          (compGroupIso (invGroupIso (GrIso-πΩ-π {A = Ω Y} 5))
            (invGroupIso (π'Gr≅πGr 5 W))))))

    module C = Chart 1 G e
    abstract
      vanishes : (c : Change) (x : fst (L.H (S₊∙ 6))) →
        fst (L.pull (Change.reduce c)) (fst P.collapse x) ≡ ∣ const∙ A.M W ∣₂
      vanishes c = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        cong ∣_∣₂ (∘∙-assoc g B.top (Change.reduce c)
          ∙ cong (g ∘∙_) (Change.top c) ∙ sym (∘∙-assoc g (s D.degree) A.top))
        ∙ cong (fst (L.pull A.top)) (T.times ∣ g ∣₂ ∙ C.period ∣ g ∣₂)
        ∙ IsGroupHom.pres1 (snd (L.pull A.top))

  abstract
    kill : (c : Change) (f : S (S B.M) →∙ Y) → ∣ f ∘∙ s (s B.bottom) ∣₂ ≡ 1π' 7 →
      ∣ f ∘∙ s (s (Change.reduce c)) ∣₂ ≡ ∣ const∙ _ _ ∣₂
    kill c f p = lift-null f (Change.reduce c)
      (PT.rec (ST.squash₂ _ _) (λ { (v , q) → cong (fst (L.pull (Change.reduce c))) (sym q)
        ∙ vanishes c v }) (ker∈im (P.at-cone ∣ down (down f) ∣₂) (null f B.bottom p)))
