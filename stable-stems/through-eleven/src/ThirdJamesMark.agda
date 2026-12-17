{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdJamesMark where

-- For every compatible James map, the desuspensions of twice
-- the marked third stem have first James invariant η₅.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Sum.Base as Sum using ()
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Empty as Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Cyclic120 using (module Chart)
open import UnstableClient using (six-three)
open import StableStems.ClassicalLow using (first)
open import SuspendedEtaChain using (η₄; η₅; η₅-nonzero; classify₆₅)
open import StemSeven.JamesEtaLift using (eta-lift)
open import PrimaryBoundary using (module W)
open import StemSeven.FourthStem using (q)
open import JamesTest using (James; Agreement)
import StemSeven.JamesSuspension as X
import JamesRimPrimaryLift as J
import CayleyDicksonOrder as CD
import LoopHopf
import BinaryRead
open IsGroupHom
open S using (∣_∣₂)

module L = LoopHopf.Between (S₊∙ 2) (S₊∙ 4)
D = π'Gr 5 (S₊∙ 3)
E² = compGroupHom X.first W.E
Marked : fst D → Type₀
Marked d = fst E² d ≡ pos 2 ℤ[ W.GΣ ]· fst W.E ∣ q ∣₂

private
  module C = Chart 11 D six-three
  span : (x : fst D) → Σ[ n ∈ ℤ ] n ℤ[ D ]· C.generator ≡ x
  span x = pos (fst (invEq (fst six-three) x)) , C.generates x
  scale = Torsion.scale D (π'-comm 4 {A = S₊∙ 3}) 6

module On (h : James) (p : Agreement h) where
  H = L.H h 4
  module Test = BinaryRead.On C.generator span H
  private
    read = π'∘∙Hom 4 J.read-word
    test = π'∘∙Hom 4 h
    abstract
      triangle : (v : fst (π'Gr 4 J.stage)) → fst H (fst (L.Source.up 4) (fst read v))
        ≡ fst (suspMapπ'Hom {A = S₊∙ 4} 4) (fst (J.Q.A→B 4) v)
      triangle = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong (fst (compGroupHom test (L.Target.up 4))) (Iso.ret (fst (L.Source.adj 4)) ∣ J.read-word ∘∙ u ∣₂)
          ∙ cong (fst (L.Target.up 4)) (cong ∣_∣₂ (sym (∘∙-assoc h J.read-word u)
            ∙ cong (_∘∙ u) p ∙ ∘∙-assoc _ J.collapse u))
          ∙ sym (cong ∣_∣₂ (bot□ {A = S₊∙ 4} 4 (J.collapse ∘∙ u)))

      nz : ¬ isInKer H C.generator
      nz = Test.detects λ z → T.rec isProp⊥ (λ { (v , t) → η₅-nonzero
        (sym (triangle v ∙ cong (fst (suspMapπ'Hom {A = S₊∙ 4} 4)) t) ∙ z _) }) eta-lift

  abstract
    mark : (d : fst D) → Marked d → fst H d ≡ ∣ η₅ ∣₂
    mark d t = Sum.rec (λ z → Empty.rec (CD.twelve-nonzero
      (multiply W.GΣ _ 6 2 ∙ cong (pos 6 ℤ[ W.GΣ ]·_) (sym t)
        ∙ sym (homPresℤ· E² d (pos 6)) ∙ cong (fst E²)
          (Test.transfer nz (Chart.period 1 _ (first 2) _) scale
            (sym (multiply D C.generator 2 6) ∙ C.period _) d z)
        ∙ pres1 (snd E²)))) (λ e → e) (classify₆₅ (fst H d))
