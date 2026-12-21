{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreAttaching where

-- Changing the top cell by a degree annihilating [S⁶,ΩS³]
-- makes the pullback of a Moore extension unique on classes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Exact using (ker∈im)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquiv→GroupHom; GroupIso→GroupEquiv; compGroupIso; invGroupIso)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Cyclic120 using (module Chart)
open import UnstableClient using (seven-three; eight-three; ten-three)
open import SuspendedEtaChain using (η₃)
open import LowMooreAdjoint using (S; s; up; down; natural; composition; up-zero; cancel)
open import LowMooreChange using (Change; module Given)
open import LowMooreSource using (K; ν′; four; module Four; module Eight)
open import LowMooreAttach using (Extension)
open import MooreReduction using (reduction)
import LowMoore
open import Cubical.Homotopy.Group.Base using (π'Gr; π'; π'Gr≅πGr; GrIso-πΩ-π)
import Puppe
import MuEta
open IsGroupHom

private
  module D = LowMoore.Space 4 2
  Y = S₊∙ 3
  module L = Puppe.Loops Y
  module R = Puppe.Spheres (S₊∙ 2)
  module P = L.Sequence Four.degree
  module U = GroupStr (snd (L.H Four.M))
  module V = GroupStr (snd (L.H (S₊∙ 5)))
  module W = GroupStr (snd (L.H Eight.M))
  module C = Chart 1 (L.H (S₊∙ 6)) (compGroupEquiv seven-three (R.sphere 5))
  module C₂ = Chart 1 (π'Gr 5 (Ω Y)) (compGroupEquiv seven-three (GroupIso→GroupEquiv
    (compGroupIso (π'Gr≅πGr 6 Y) (compGroupIso (invGroupIso (GrIso-πΩ-π {A = Y} 5))
      (invGroupIso (π'Gr≅πGr 5 (Ω Y)))))))
  e = GroupEquiv→GroupHom (R.sphere 4)
  G = L.H Four.M
  H = L.H (S₊∙ 9)
  module O = Chart 14 H (compGroupEquiv ten-three (R.sphere 8))

  opaque
    odd : (w : π' 6 Y) → pos 4 ℤ[ π'Gr 5 Y ]· w ≡ ∣ const∙ _ _ ∣₂ →
      (x : fst G) → fst P.restrict x ≡ fst e w →
      (v : S₊∙ 9 →∙ Four.M) → fst (L.pull v) x ≡ ∣ const∙ _ _ ∣₂
    odd z torsion x p v = let u = L.pull v ; y = fst u x in
      sym (snd (inverse 15 8 2 1 refl) H y (O.period y))
      ∙ cong (pos 2 ℤ[ H ]·_) (sym (homPresℤ· u x (pos 8)) ∙ cong (fst u) eight ∙ pres1 (snd u))
      ∙ rUnitℤ· H (pos 2)
      where
      annihilate : fst P.restrict (pos 4 ℤ[ G ]· x) ≡ ∣ const∙ _ _ ∣₂
      annihilate = homPresℤ· P.restrict x (pos 4)
        ∙ cong (pos 4 ℤ[ L.H (S₊∙ 5) ]·_) p ∙ sym (homPresℤ· e z (pos 4))
        ∙ cong (fst e) torsion ∙ pres1 (snd e)
      eight : pos 8 ℤ[ G ]· x ≡ ∣ const∙ _ _ ∣₂
      eight = multiply G x 2 4
        ∙ T.rec (ST.squash₂ _ _) (λ { (w , q) → cong (pos 2 ℤ[ G ]·_) (sym q)
          ∙ sym (homPresℤ· P.collapse w (pos 2)) ∙ cong (fst P.collapse) (C.period w)
          ∙ pres1 (snd P.collapse) }) (ker∈im (P.at-cone _) annihilate)

module Pull (c : Change) where
  open Change c
  F = L.pull reduce

  opaque
    kills : (x : fst (L.H (S₊∙ 6))) → fst F (fst P.collapse x) ≡ W.1g
    kills = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong ∣_∣₂ (∘∙-assoc g Four.top reduce
        ∙ cong (g ∘∙_) top ∙ sym (∘∙-assoc g (s D.degree) Eight.top))
      ∙ cong (fst (L.pull Eight.top)) (D.Into.times (Ω Y) ∣ g ∣₂ ∙ C₂.period ∣ g ∣₂)
      ∙ pres1 (snd (L.pull Eight.top))

    independent : (x y : fst (L.H Four.M)) → fst P.restrict x ≡ fst P.restrict y → fst F x ≡ fst F y
    independent x y p = GroupTheory.·CancelR (L.H K) (W.inv (fst F y))
      (cong (fst F x W.·_) (sym (presinv (snd F) y))
        ∙ sym (pres· (snd F) x (U.inv y))
        ∙ T.rec (W.is-set _ _) (λ { (v , q) → cong (fst F) (sym q) ∙ kills v })
          (ker∈im (P.at-cone (x U.· U.inv y))
            (pres· (snd P.restrict) x (U.inv y)
              ∙ cong₂ V._·_ p (presinv (snd P.restrict) y)
              ∙ V.·InvR _))
        ∙ sym (W.·InvR _))

module Fixed (c : Change) (z : π' 6 Y) (torsion : pos 4 ℤ[ π'Gr 5 Y ]· z ≡ ∣ const∙ _ _ ∣₂) where
  record Presentation : Type₀ where
    field
      h : Four.M →∙ Ω Y
      low : fst P.restrict ∣ h ∣₂ ≡ fst e z

    private
      g = Change.reduce c
      t₄ = up h

    attach : Extension η₃ z
    Extension.t attach = t₄ ∘∙ s g
    Extension.restrict attach = cong ∣_∣₂ (∘∙-assoc t₄ (s g) (s Eight.bottom)
      ∙ cong (t₄ ∘∙_) (Change.bottom c) ∙ sym (natural h Four.bottom))
      ∙ cong (ST.map up) low ∙ retract z
      where
      retract : (x : π' 6 Y) → ST.map up (fst e x) ≡ x
      retract = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂ (cancel u)
    Extension.left attach = cong ∣_∣₂ (cong (η₃ ∘∙_) (composition t₄ (s g))
      ∙ sym (∘∙-assoc η₃ (s t₄) (s (s g))))
      ∙ Given.kill eight-three c (η₃ ∘∙ s t₄)
        (cong ∣_∣₂ (∘∙-assoc η₃ (s t₄) (s (s Four.bottom))
          ∙ cong (η₃ ∘∙_) (sym (composition t₄ (s Four.bottom)))) ∙ MuEta.null (t₄ ∘∙ s Four.bottom))
    Extension.right attach v = cong ∣_∣₂ (∘∙-assoc t₄ (s g) (s v)
      ∙ cong (t₄ ∘∙_) (sym (composition g v)) ∙ sym (natural h (g ∘∙ v)))
      ∙ cong (ST.map up) (odd z torsion ∣ h ∣₂ low (g ∘∙ v)) ∙ cong ∣_∣₂ up-zero

    formula : ∣ Extension.t attach ∣₂ ≡ ST.map up (fst (Pull.F c) ∣ h ∣₂)
    formula = sym (cong ∣_∣₂ (natural h (Change.reduce c)))

  private
    value : Presentation → Puppe.Maps (S K) Y
    value d = ∣ Extension.t (Presentation.attach d) ∣₂

    opaque
      independent : (d e : Presentation) → value d ≡ value e
      independent d e = Presentation.formula d
        ∙ cong (ST.map up) (Pull.independent c ∣ Presentation.h d ∣₂ ∣ Presentation.h e ∣₂
          (Presentation.low d ∙ sym (Presentation.low e))) ∙ sym (Presentation.formula e)


      present : (x : fst G) → fst P.restrict x ≡ fst e z → T.∥ Presentation ∥₁
      present = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → T.squash₁ _ _))
        λ h p → T.∣ record { h = h ; low = p } ∣₁

      obstruction : (x : π' 6 Y) →
        fst P.attach (fst e x) ≡ fst e (pos 4 ℤ[ π'Gr 5 Y ]· x)
      obstruction = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        R.natural 4 4 Four.degree u ∙ cong (fst e) (Four.Into.times Y ∣ u ∣₂)

    select : T.∥ Presentation ∥₁ → Puppe.Maps (S K) Y
    select = T.rec→Set ST.squash₂ value independent

  presentations : T.∥ Presentation ∥₁
  presentations = T.rec T.squash₁ (λ { (x , p) → present x p })
    (ker∈im (P.at-bottom _) (obstruction z ∙ cong (fst e) torsion ∙ pres1 (snd e)))

  attaching : Puppe.Maps (S K) Y
  attaching = select presentations

  computes : (d : Presentation) → attaching ≡ value d
  computes d = cong select (T.squash₁ presentations T.∣ d ∣₁)

open Fixed reduction ν′ four public
