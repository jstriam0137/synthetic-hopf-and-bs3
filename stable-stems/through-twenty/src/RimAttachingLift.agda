{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimAttachingLift where

-- Triple the primitive class in the James fibre. It is the boundary
-- of a class on the second stage, and after doubling we may arrange
-- that this class maps to zero on ΩS⁵. Thus it is a multiple of the
-- third attaching class and is killed by precomposition with α₁.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
import Cubical.Foundations.Isomorphism
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.JamesBoundary using (third-attaching)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.JamesReading as J using (module M)
open import StemSeven.PrimaryAssembly using (james-nonzero)
open import StemSeven.FourthStem using (q; chart; two-cosets)
open import StemSeven.SixOdd using (two-zero)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (nine-three; fourth-stem; double-injective)
open import StableStems.Third using (generator)
open import RimShift using (module Lo)
open import ThirdCellTest using (twice)
open import MixedJames using (attach)
open import BetaOne as B using (α₁)
import StemSeven.SixKernel as Six
import StemSeven.JamesDescent as D
import StemSeven.JamesKernel as JK
import StemSeven.EtaPre as Pre
import ThirdAction
import RimPrimitive as P
import AdditiveAdjunction
import EtaAdjointBoundary
open IsGroupHom

a = α₁ 5
b = α₁ 8
ea = suspMap 12 a
pre = Pre.With.At.by a M.stage
module R = M.InDegree 10
module Adj = AdditiveAdjunction.On.At M.stage
U = π'Gr 10 M.stage
Z = π'Gr 11 (S₊∙ 5)
input = S₊∙ 11 →∙ M.stage
Origin : fst P.H → input → Type₀
Origin v x = (fst Lo.δ ∣ x ∣₂ ≡ pos 3 ℤ[ P.H ]· (pos 2 ℤ[ P.H ]· v)) ×
  (isInKer R.realize ∣ x ∣₂ × (Adj.down 9 x ∘∙ a ≡ const∙ _ _))

private
  module A = Six.Lower q chart (fourth-stem 1)
  module X = GroupStr (snd U)
  module Y = GroupStr (snd Z)
  module W = GroupStr (snd P.H)
  E = suspMapπ'Hom {A = S₊∙ 4} 10
  step = GroupIso→GroupHom (Adj.adj 12)

  abstract
    two : (x : fst Z) → isInIm E (pos 2 ℤ[ Z ]· x)
    two x = T.map (λ { (v , t) → fst Six.first v , isInjective→isMono D.double double-injective
      (t ∙ sym (homPresℤ· D.double x (pos 2))) })
      (A.descent 2 (two-zero (two-cosets james-nonzero)) x)

    kills : isInKer pre JK.generator
    kills = cong ∣_∣₂ (∘∙-assoc J.identity third-attaching ea)
      ∙ cong (fst (π'∘∙Hom 13 J.identity))
        (cong (fst attach) (B.step 5 ∙ B.α₁-class 6)
          ∙ homPresℤ· attach ∣ generator 6 ∣₂ (pos 16)
          ∙ sym twice ∙ cong (pos 2 ℤ[ MixedJames.A ]·_) ThirdAction.vanishing
          ∙ rUnitℤ· MixedJames.A (pos 2))
      ∙ pres1 (snd (π'∘∙Hom 13 J.identity))

    pre-zero : (x : fst U) → isInKer R.realize x → isInKer pre x
    pre-zero x h = T.rec (ST.squash₂ _ _) (λ { (n , t) →
      cong (fst pre) (sym t) ∙ homPresℤ· pre JK.generator n
        ∙ cong (n ℤ[ π'Gr 13 M.stage ]·_) kills ∙ rUnitℤ· _ n }) (JK.span x h)

    pull : (x : input) → isInKer R.realize ∣ x ∣₂ →
      T.∥ Adj.down 9 x ∘∙ a ≡ const∙ _ _ ∥₁
    pull x h = Cubical.Foundations.Isomorphism.Iso.fun ST.PathIdTrunc₀Iso
      (sym (EtaAdjointBoundary.With.down a M.stage ∣ x ∣₂)
        ∙ cong (fst step) (pre-zero _ h) ∙ pres1 (snd step))

    adjusted : (v : fst P.H) → isInKer P.p (pos 3 ℤ[ P.H ]· v) →
      T.∥ Σ[ x ∈ fst U ] (fst Lo.δ x ≡ pos 3 ℤ[ P.H ]· (pos 2 ℤ[ P.H ]· v)) ×
        isInKer R.realize x ∥₁
    adjusted v p = T.rec T.squash₁ (λ { (u , t) →
      T.map (λ { (w , r) → let y = fst (M.Q.A→B 10) w in let x = pos 2 ℤ[ U ]· u
        in (x X.· X.inv y) ,
          (pres· (snd Lo.δ) x _ ∙ cong (fst Lo.δ x W.·_)
             (presinv (snd Lo.δ) y ∙ cong W.inv (Lo.killed w) ∙ GroupTheory.inv1g P.H)
           ∙ W.·IdR _ ∙ homPresℤ· Lo.δ u (pos 2)
           ∙ cong (pos 2 ℤ[ P.H ]·_) t ∙ sym (multiply P.H v 2 3) ∙ multiply P.H v 3 2) ,
          (pres· (snd R.realize) x _ ∙ cong₂ Y._·_
            (homPresℤ· R.realize u (pos 2))
            (presinv (snd R.realize) y ∙ cong Y.inv (R.realize-bottom w ∙ r))
           ∙ Y.·InvR _) }) (two (fst R.realize u)) }) (Lo.exact-next _ p)

abstract
  obtain : (v : fst P.H) (z : fst P.V) → fst P.p v ≡ fst P.E z →
    T.∥ Σ[ x ∈ input ] Origin v x ∥₁
  obtain v z p = T.rec T.squash₁ (λ { (x , t , r) → see x t r })
    (adjusted v (homPresℤ· P.p v (pos 3) ∙ cong (pos 3 ℤ[ π'Gr 9 (S₊∙ 4) ]·_) p
      ∙ sym (homPresℤ· P.E z (pos 3))
      ∙ cong (fst P.E) (Chart.period 2 _ nine-three z) ∙ pres1 (snd P.E)))
    where
    see : (x : fst U) → fst Lo.δ x ≡ pos 3 ℤ[ P.H ]· (pos 2 ℤ[ P.H ]· v) →
      isInKer R.realize x → T.∥ Σ[ x ∈ input ] Origin v x ∥₁
    see = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → T.squash₁))
      λ x t r → T.map (λ e → x , t , r , e) (pull x r)
