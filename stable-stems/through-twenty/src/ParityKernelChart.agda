{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ParityKernelChart where

-- A nonzero homomorphism of exponent two on C(2m) × C₂ × L
-- which vanishes on the marked short axis, with L 2-divisible,
-- has kernel C(m) × C₂ × L. The statement keeps the short axis.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤAbGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
import CyclicImageParity
import CyclicSubgroupChart
open IsGroupHom

open import CyclicInvolutionAction public using (C; Model)

module At (d n : ℕ) (size : suc (suc d) · 2 ≡ suc n)
  (L : Group₀) (halves : (v : fst L) → T.∥ Σ[ u ∈ fst L ] GroupStr._·_ (snd L) u u ≡ v ∥₁) where
  m = suc (suc d)
  module Action = CyclicInvolutionAction.At n L halves
  open Action public using (G; Whole; mark)
  Reduced = Model m L
  private
    comm : Comm G
    comm = AbGroupStr.+Comm (snd (ℤAbGroup/ suc n))
    module S = CyclicSubgroupChart.At comm d 1 n size idGroupEquiv
    module P = S.A
    Restricted = DirProd (DirProd S.B.group (C 2)) L
    code : GroupEquiv Reduced Restricted
    code = GroupEquivDirProd (GroupEquivDirProd S.chart idGroupEquiv) idGroupEquiv
    put : GroupHom Restricted Whole
    fst put (((x , _) , b) , v) = (x , b) , v
    snd put = makeIsGroupHom λ _ _ → refl

  short : fst Reduced
  short = ((0 , tt) , (1 , tt)) , GroupStr.1g (snd L)

  module For {Y : Group₀} (f : GroupHom Whole Y) (bit : (x : fst Whole) → Period 2 Y (fst f x))
    (nz : ¬ ((x : fst Whole) → isInKer f x)) (off : isInKer f mark) where
    private
      open Action using (axis)
      open Action.For f bit off using (a; split)
      abstract
        live : ¬ isInKer a P.generator
        live h = nz λ { ((x , b) , v) → split x b v ∙ cong (fst a) (sym (P.generates x))
          ∙ homPresℤ· a P.generator (pos (fst x))
          ∙ cong (pos (fst x) ℤ[ Y ]·_) h ∙ rUnitℤ· Y (pos (fst x)) }

      module Filter = CyclicImageParity.Test comm a P.generator (bit (fst axis P.generator)) live
      abstract
        reflect : (x : fst G) → isInKer a x → Period m G x
        reflect x q = let y , p = Filter.even x (fst x) (P.generates x) q
          in cong (pos m ℤ[ G ]·_) (sym p) ∙ sym (multiply G y m 2)
             ∙ cong (λ j → pos j ℤ[ G ]· y) size ∙ P.period y

        lands : (z : fst Restricted) → isInKer f (fst put z)
        lands (((x , h) , b) , v) = let y , p = P.divide (suc d) 2 size x h
          in split x b v ∙ cong (fst a) (sym p) ∙ homPresℤ· a y (pos 2) ∙ bit (fst axis y)

      project : GroupHom Restricted (kerGroup f)
      fst project z = fst put z , lands z
      snd project = makeIsGroupHom λ _ _ → kerGroup≡ f refl

      abstract
        mono : isInjective project
        mono z p = ≡-× (≡-× (kerGroup≡ S.B.scale (cong (λ u → fst (fst (fst u))) p))
          (cong (λ u → snd (fst (fst u))) p)) (cong (λ u → snd (fst u)) p)

        onto : isSurjective project
        onto (((x , b) , v) , h) = T.∣ (((x , reflect x (sym (split x b v) ∙ h)) , b) , v) , kerGroup≡ f refl ∣₁

    chart : GroupEquiv Reduced (kerGroup f)
    chart = compGroupEquiv code (BijectionIsoToGroupEquiv (bijIso project mono onto))

    abstract
      marked : fst (fst (fst chart) short) ≡ mark
      marked = ≡-× (≡-× (cong fst (pres1 (snd S.chart))) refl) refl

      -- Every other involution-valued character killing the short
      -- axis vanishes on this same kernel.
      controls : {Z : Group₀} (g : GroupHom Whole Z)
        (small : (x : fst Whole) → Period 2 Z (fst g x)) → isInKer g mark →
        (x : fst Whole) → isInKer f x → isInKer g x
      controls {Z} g small vanish ((x , b) , v) h =
        let y , p = Filter.even x (fst x) (P.generates x) (sym (split x b v) ∙ h)
        in Other.split x b v ∙ cong (fst Other.a) (sym p)
          ∙ homPresℤ· Other.a y (pos 2) ∙ small (fst axis y)
        where
        module Other = Action.For g small vanish
