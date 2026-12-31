{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenElevenIndeterminacy where

-- A₁₀ has a single cyclic factor of order eight, and E₁₀
-- maps its fourth torsion into involutions. The lift of twice
-- the long generator tests all doubles coming from S¹⁰.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)

private module CyclicDoubles where
  -- A cyclic group of fourth powers controls the doubled image of
  -- a map f if every element of order at most four maps into the
  -- involutions. Test a further map on one nonzero double.
  open import Cubical.Data.Sum.Base as Sum using (inl; inr)
  open import Cubical.Relation.Nullary using (¬_; Discrete; yes; no)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  import Cubical.Algebra.Group.Properties
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import FourthPowerLine using (module In)
  open IsGroupHom

  module At {G B Z : Group₀} (c : Comm G) (f : GroupHom G B) (E : GroupHom B Z)
      (line : In.Unique (Torsion.group G c 8))
      (large : (y : fst G) → Period 8 G y → ¬ isInKer f (pos 2 ℤ[ G ]· y) → ¬ Period 4 G y)
      (decide : T.∥ Discrete (fst B) ∥₁)
      (small : (y : fst G) → Period 24 G y)
      (eight : (u : fst B) → Period 8 B u)
      (x : fst B) (live : ¬ Period 4 B x) (dead : isInKer E (pos 4 ℤ[ B ]· x))
      (lift : isInIm f (pos 2 ℤ[ B ]· x)) where
    private
      module A = GroupStr (snd G)
      module V = GroupStr (snd B)
      module W = GroupStr (snd Z)
      module D = Torsion G c 8
      double = compGroupHom (Torsion.scale G c 2) f
      through = compGroupHom double E
      p = Torsion.scale G c 4
      abstract
        binary : (y : fst G) → Period 8 G (pos 9 ℤ[ G ]· y)
        binary y = sym (multiply G y 8 9) ∙ multiply G y 3 24
          ∙ cong (pos 3 ℤ[ G ]·_) (small y) ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· G (pos 3)

        forget : (y : fst G) → fst f (pos 9 ℤ[ G ]· y) ≡ fst f y
        forget y = homPresℤ· f y (pos 9) ∙ cong (fst f y V.·_) (eight (fst f y)) ∙ V.·IdR _

        vanish : (y : fst G) → Period 8 G y → Period 4 G y → isInKer through y
        vanish y t q = cong (fst E) (T.rec (V.is-set _ _) choose decide) ∙ pres1 (snd E)
          where
          choose : Discrete (fst B) → isInKer double y
          choose d with d (fst double y) V.1g
          ... | yes w = w
          ... | no w = Empty.rec (large y t w q)

        test : (u : fst D.group) → fst f (fst u) ≡ pos 2 ℤ[ B ]· x →
          (v : fst D.group) → isInKer through (fst v)
        test u t v = Sum.rec (λ z → vanish (fst v) (snd v) (cong fst z)) (λ z →
          let q = fst v A.· A.inv (fst u)
              a = pres· (snd p) (fst v) (A.inv (fst u))
                ∙ cong₂ A._·_ (cong fst z) (presinv (snd p) (fst u)) ∙ A.·InvR _
              b = cong (fst E) (homPresℤ· f (fst u) (pos 2)
                ∙ cong (pos 2 ℤ[ B ]·_) t ∙ sym (multiply B x 2 2)) ∙ dead
          in sym (W.·IdR _) ∙ cong (fst through (fst v) W.·_)
            (sym (presinv (snd through) (fst u) ∙ cong W.inv b
              ∙ Cubical.Algebra.Group.Properties.GroupTheory.inv1g Z))
            ∙ sym (pres· (snd through) (fst v) (A.inv (fst u)))
            ∙ vanish q (snd (GroupStr._·_ (snd D.group) v (GroupStr.inv (snd D.group) u))) a)
          (line u v (λ z → large (fst u) (snd u)
            (λ g → live (multiply B x 2 2 ∙ cong (pos 2 ℤ[ B ]·_) (sym t)
              ∙ sym (homPresℤ· f (fst u) (pos 2)) ∙ g)) (cong fst z)))

    abstract
      kill : (y : fst G) → Period 2 Z (fst E (fst f y))
      kill y = sym (homPresℤ· E (fst f y) (pos 2))
        ∙ cong (fst E) (cong (pos 2 ℤ[ B ]·_) (sym (forget y)) ∙ sym (homPresℤ· f (pos 9 ℤ[ G ]· y) (pos 2)))
        ∙ T.rec (W.is-set _ _) (λ { (v , t) → test (pos 9 ℤ[ G ]· v , binary v) (forget v ∙ t)
          (pos 9 ℤ[ G ]· y , binary y) }) lift

open import Cubical.Data.Sigma using (discreteΣ)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Relation.Nullary using (Discrete; EquivPresDiscrete)
import Cubical.HITs.SetTruncation as ST
open import EighteenBinaryBounds using (A; c)
open import EighteenTenFibre using (E₁₀)
open import EighteenTwelveEta using (double)
open import EighteenElevenFourth using (from-ten)
open import EighteenElevenSelection using (generator; long)
open import EighteenElevenXi using (half)
import EighteenTenBinary as Ten
import EighteenTenElevenIntegral as Integral
import EighteenRimIntegral as Rim
import FourthPowerLine

open IsGroupHom

private
  abstract
    dec : T.∥ Discrete (fst (A 11)) ∥₁
    dec = T.map (λ e → EquivPresDiscrete (fst e)
      (discreteΣ discreteFin (λ _ → discreteΣ discreteFin (λ _ → discreteFin))))
      Integral.twenty-nine-eleven

    zero : isInKer double (pos 4 ℤ[ A 11 ]· generator)
    zero = T.rec (ST.squash₂ _ _) (λ { (v , p , _) →
      cong (fst double) (multiply (A 11) generator 2 2)
        ∙ homPresℤ· double _ (pos 2) ∙ cong (pos 2 ℤ[ A 13 ]·_) p
        ∙ sym (multiply (A 13) v 2 4) ∙ Rim.eight v }) half

  module Test = CyclicDoubles.At (c 10) E₁₀ double (FourthPowerLine.from-first Ten.chart)
    Ten.large dec Integral.twenty-four Integral.eight generator (snd long) zero (from-ten generator)

abstract
  triple : (v : fst (A 10)) → Period 2 (A 13) (fst double (fst E₁₀ v))
  triple = Test.kill
