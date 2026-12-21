{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChangCorrection where

-- Desuspend the marked middle column to S⁴. The quadruple can
-- be filled already on S⁴, whereas the η-product is precisely
-- the nonzero Whitehead rim. This distinguishes the two fillings.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; abs·; abs→⊎)
import Cubical.Data.Nat as N
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; ℤ·-negsuc)
import HopfKernel.WhiteheadSquare as Squares
open Squares.Four using (whitehead-invariant)
open import HopfLiftDesuspension using (suspend-composite-at)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import StemSeven.JamesEta using (η₆; η₇; module W₄; wη)
import StemSeven.TripledStem as H₀
import StemSeven.JamesFibre as JF
import StemSeven.JamesSuspension as S
import StemSeven.JamesCorrection as D
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.QuaternionicBoundary using (six-three)
open import UnstableEta using (seven-three)
open import UnstableEta using (survives-seven; a₇)

open IsGroupHom

G = π'Gr 6 (S₊∙ 4)
K = π'Gr 7 (S₊∙ 4)
P = π'Gr 7 (S₊∙ 5)
module U = GroupStr (snd G)
module V = GroupStr (snd K)
module R = GroupStr (snd P)
module At (q : JF.Map) (chart : JF.Chart q) where
  module M = D.On q chart
  open M using (module A; module B; a; t; d)
  y = pos 3 ℤ[ G ]· t
  private
    module Z = GroupStr (snd ℤGroup)
    H = GroupHom-HopfInvariant-π' 2
    T = π'Gr 6 (S₊∙ 7)
    T₃ = Torsion.scale P (π'-comm 6 {A = S₊∙ 5}) 3

    module L = GroupStr (snd A.D)
    post = A.Q.A→B 6
    gen : fst T
    gen = ST.∣ idfun∙ (S₊∙ 7) ∣₂
    Q : fst G
    Q = ST.∣ q ∣₂

    abstract
      lifts : isInKer A.∂ d
      lifts = pres· (snd A.∂) W₄.square _
        ∙ cong₂ L._·_ (sym (snd (A.representative W₄.square))) (presinv (snd A.∂) t)
        ∙ L.·InvR _

      weight : abs (fst H d) ≡ 2
      weight = cong abs (pres· (snd H) W₄.square _ ∙ cong (fst H W₄.square Z.·_)
        (presinv (snd H) t ∙ cong Z.inv (S.first-invariant a) ∙ GroupTheory.inv1g ℤGroup)
        ∙ Z.·IdR _) ∙ whitehead-invariant

      coefficient : (k : ℤ) → d ≡ k ℤ[ G ]· Q → abs k ≡ 2
      coefficient k r = sym (N.·-identityʳ (abs k))
        ∙ cong (abs k N.·_) (sym (S.unit q chart)) ∙ sym (abs· k (fst H Q))
        ∙ cong abs (ℤ·≡· k (fst H Q) ∙ sym (homPresℤ· H Q k) ∙ cong (fst H) (sym r))
        ∙ weight


      raised : (k : ℤ) → d ≡ k ℤ[ G ]· Q →
        R.inv (fst W₄.E t) ≡ k ℤ[ P ]· fst W₄.E ST.∣ q ∣₂
      raised k r = sym (pres· (snd W₄.E) W₄.square (U.inv t)
        ∙ cong₂ R._·_ W₄.square-suspends-to-zero (presinv (snd W₄.E) t) ∙ R.·IdL _)
        ∙ cong (fst W₄.E) r ∙ homPresℤ· W₄.E Q k

      two : pos 2 ℤ[ K ]· wη ≡ V.1g
      two = cong (pos 2 ℤ[ K ]·_) M.correction ∙ sym (homPresℤ· B.E (D.precompose a) (pos 2))
        ∙ cong (fst B.E) (Chart.period 1 _ seven-three (D.precompose a)) ∙ pres1 (snd B.E)

      natural : (z : fst A.D₃) → fst S.byEta (fst A.E z) ≡ fst B.E (D.precompose z)
      natural = D.suspend-product

  abstract
    four : pos 4 ℤ[ G ]· y ≡ U.1g
    four = sym (multiply G t 4 3) ∙ sym (homPresℤ· A.E a (pos 12))
        ∙ cong (fst A.E) (Chart.period 11 _ six-three a) ∙ pres1 (snd A.E)

    by : fst S.byEta y ≡ wη
    by = homPresℤ· S.byEta t (pos 3)
        ∙ cong (pos 3 ℤ[ K ]·_) (natural a ∙ sym M.correction)
        ∙ cong (wη V.·_) two ∙ V.·IdR _


  abstract
    coefficient-six : PT.∥ Σ[ k ∈ ℤ ] (abs k ≡ 2) ×
      (R.inv (fst W₄.E y) ≡ pos 3 ℤ[ P ]· (k ℤ[ P ]· fst W₄.E ST.∣ q ∣₂)) ∥₁
    coefficient-six = PT.map (λ { (u , p) →
      produce (fst (πₙ'Sⁿ-gen-by-idfun 6 u)) (sym p
        ∙ cong (fst post) (snd (πₙ'Sⁿ-gen-by-idfun 6 u))
        ∙ homPresℤ· post gen (fst (πₙ'Sⁿ-gen-by-idfun 6 u))
        ∙ cong (fst (πₙ'Sⁿ-gen-by-idfun 6 u) ℤ[ G ]·_) (cong ST.∣_∣₂ (∘∙-idˡ q))) })
      (A.Q.Ker-B→fib⊂Im-A→B 5 d lifts)
      where
      produce : (k : ℤ) → d ≡ k ℤ[ G ]· Q → Σ[ l ∈ ℤ ] (abs l ≡ 2) ×
        (R.inv (fst W₄.E y) ≡ pos 3 ℤ[ P ]· (l ℤ[ P ]· fst W₄.E ST.∣ q ∣₂))
      produce k r = k , coefficient k r , cong R.inv (homPresℤ· W₄.E t (pos 3))
        ∙ sym (presinv (snd T₃) (fst W₄.E t)) ∙ cong (fst T₃) (raised k r)
open At H₀.q H₀.chart public using (y; four; by; coefficient-six)

private
  module N₀ = D.On H₀.q H₀.chart

abstract
  nonzero : ¬ (wη ≡ V.1g)
  nonzero h = survives-seven (N₀.B.injective a₇
    (cong (fst N₀.B.∂) (sym N₀.correction ∙ h) ∙ pres1 (snd N₀.B.∂)))
