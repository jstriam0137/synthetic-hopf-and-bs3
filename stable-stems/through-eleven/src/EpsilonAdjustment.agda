{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EpsilonAdjustment where

-- The James lift need only vanish modulo the image of left η₁₀.
-- A bottom correction realizes every element of that image. In
-- particular no choice of the μ representative is required.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc; constantPointed≡)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π'; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StableStems.Vanishing using (fourth-stem)
open import StemSeven.TorsionTransfer using (module Torsion)
open import LowProducts using (η; ν)
open import SuspensionComposition using (iterate; module Post)
open import MuClassification using (C₂; K; Candidate; with-representative; module Charts; exists)
open import SplitKernel using (a₁)
open import NineQuotient using (at-eleven; survived)
open import MuProduct using (Nine; ν³; cube-axis)
open import SevenFibreHopf using (module Adj)
open import ThreeImage using (module JamesLift; bottom; η₂; E₂)
open import LowerPeriod using (Epsilon; from-three)
open import TenthSuspensions using (A; E₉)
import JamesRimPrimaryLift as Stage
import LowDescent
import NineKernel
import HopfCoordinates
import UnstableClient as U

left : GroupHom Nine (A 10)
left = π'∘∙Hom 19 (η 7)

private
  open IsGroupHom
  module N = GroupStr (snd (A 10))
  module B = GroupStr (snd (π'Gr 12 (S₊∙ 4)))
  module V = GroupStr (snd K)
  low = π'Gr 11 (S₊∙ 3)
  E = suspMapπ'Hom {A = S₊∙ 3} 11
  up = iterate 11 2 8
  scale = Torsion.scale (A 9) (π'-comm 17 {A = S₊∙ 9}) 9
  test = compGroupHom from-three (compGroupHom scale E₉)
  lifts = compGroupHom bottom test

  abstract
    cube-zero : isInKer left ν³
    cube-zero = cong ∣_∣₂ (sym (∘∙-assoc (η 7) (ν 6) (ν 9 ∘∙ ν 12)))
      ∙ cong (ST.map (_∘∙ (ν 9 ∘∙ ν 12)))
        (isContr→isProp (fourth-stem 4) ∣ η 7 ∘∙ ν 6 ∣₂ (1π' 14))
      ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

    bit : (i : fst C₂) → pos 9 ℤ[ C₂ ]· i ≡ i
    bit = ℤ/2-elim {A = λ i → pos 9 ℤ[ C₂ ]· i ≡ i} refl refl

  module Basis (c : Candidate) where
    t = fst (with-representative c)
    lo = Charts.twelve-three t
    hi = at-eleven c
    h = compGroupHom (GroupEquiv→GroupHom hi) left

    abstract
      -- The last two coordinates are suspensions from S³.
      tail : (v : fst K) → fst (fst hi) ((0 , tt) , v) ≡ fst up (fst (fst lo) v)
      tail v = survived c ((0 , tt) , v)
        ∙ cong (fst NineKernel.stable) (HopfCoordinates.from-six c ((0 , tt) , v))
        ∙ cong (fst (iterate 12 3 7)) (Charts.quaternionic t (0 , tt) v
          ∙ U.Q.formula 11 (fst (fst U.thirteen-seven) (0 , tt)) (fst (fst lo) v)
          ∙ cong (B._· fst E (fst (fst lo) v))
            (cong (fst (U.Q.post 11)) (pres1 (snd U.thirteen-seven))
              ∙ pres1 (snd (U.Q.post 11))) ∙ B.·IdL _)

      -- The missing first coordinate is killed by left η₁₀.
      drop : (a : fst C₂) (v : fst K) → fst h (a , v) ≡ fst h ((0 , tt) , v)
      drop = ℤ/2-elim {A = λ a → (v : fst K) → fst h (a , v) ≡ fst h ((0 , tt) , v)}
        (λ v → refl) (λ v → cong (λ z → fst h ((1 , tt) , z)) (sym (V.·IdL v))
          ∙ pres· (snd h) a₁ ((0 , tt) , v)
          ∙ cong (N._· fst h ((0 , tt) , v)) (cong (fst left) (cube-axis c) ∙ cube-zero)
          ∙ N.·IdL _)

      -- The factor 9 in the test acts trivially on these binary coordinates.
      read : (v : fst K) → fst lifts (fst (fst lo) v) ≡ fst h ((0 , tt) , v)
      read v = homPresℤ· E₉ (fst from-three (fst bottom x)) (pos 9)
        ∙ cong (pos 9 ℤ[ A 10 ]·_) (Post.natural 11 2 1 HopfMap 8 x
          ∙ cong (fst left) (sym (tail v)))
        ∙ sym (homPresℤ· h ((0 , tt) , v) (pos 9))
        ∙ cong (fst h) (≡-× (bit (0 , tt)) (≡-× (bit (fst v)) (bit (snd v))))
        where
        x : fst low
        x = fst (fst lo) v

      represent : (x : fst Nine) → isInIm lifts (fst left x)
      represent x = T.∣ fst (fst lo) (snd v) , read (snd v) ∙ sym (drop (fst v) (snd v))
        ∙ cong (fst left) (secEq (fst hi) x) ∣₁
        where
        v : fst C₂ × fst K
        v = invEq (fst hi) x

  open JamesLift using (Choice; ε′; read; collapse)
  module L = Adj (S₊∙ 2) 11
  module Q = Stage.Q
  module G = GroupStr (snd (π'Gr 11 Stage.stage))
  module H = GroupStr (snd (π'Gr 12 (S₊∙ 5)))
  correction = compGroupHom (compGroupHom η₂ (π'∘∙Hom 11 Stage.bottom)) (Q.fib→A 11)
  top = compGroupHom collapse LowDescent.Five.E₄
  out = compGroupHom (compGroupHom read L.up) test

  abstract
    base : (z : fst low) → isInKer top (fst correction z)
    base z = cong (fst LowDescent.Five.E₄)
      (Q.Im-fib→A⊂Ker-A→B 11 _ T.∣ fst (π'∘∙Hom 11 Stage.bottom) (fst η₂ z) , refl ∣₁)
      ∙ pres1 (snd LowDescent.Five.E₄)

    natural : (z : fst low) → fst out (fst correction z) ≡ fst lifts z
    natural z = cong (fst test) (agree (fst η₂ z))
      where
      open import Cubical.HITs.Susp using (toSuspPointed)
      agree : (a : fst (A 2)) →
        fst L.up (fst read (fst (Q.fib→A 11) (fst (π'∘∙Hom 11 Stage.bottom) a))) ≡ fst E₂ a
      agree = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong (fst L.up) (cong ∣_∣₂
          (sym (∘∙-assoc Stage.read-word (fst , refl) (Stage.bottom ∘∙ u))
            ∙ sym (∘∙-assoc Stage.realize Stage.bottom u)
            ∙ cong (_∘∙ u) Stage.bottom-unit))
          ∙ cong ∣_∣₂ (sym (bot□ {A = S₊∙ 2} 11 u))

    subtract : (c : Choice) (z : fst low) → fst lifts z ≡ fst out (fst c) →
      Σ[ d ∈ Choice ] Epsilon d
    subtract c z p = (v , cov) , pres· (snd out) (fst c) (G.inv w)
      ∙ cong (fst out (fst c) N.·_)
        (presinv (snd out) w ∙ cong N.inv (natural z ∙ p)) ∙ N.·InvR _
      where
      w v : fst (π'Gr 11 Stage.stage)
      w = fst correction z
      v = fst c G.· G.inv w
      cov : JamesLift.Covers v
      cov = pres· (snd top) (fst c) (G.inv w)
        ∙ cong (fst top (fst c) H.·_) (presinv (snd top) w ∙ cong H.inv (base z)
          ∙ GroupTheory.inv1g (π'Gr 12 (S₊∙ 5))) ∙ H.·IdR _ ∙ snd c

ModuloEta : Choice → Type₀
ModuloEta c = isInIm left (fst out (fst c))

abstract
  adjust : (c : Choice) → ModuloEta c → T.∥ Σ[ d ∈ Choice ] Epsilon d ∥₁
  adjust c m = T.rec T.squash₁ (λ a → T.rec T.squash₁ (λ { (x , p) →
    T.map (λ { (z , r) → subtract c z (r ∙ p) }) (Basis.represent a x) }) m) exists

  weaken : (c : Choice) → Epsilon c → ModuloEta c
  weaken c e = T.∣ GroupStr.1g (snd Nine) , pres1 (snd left) ∙ sym e ∣₁
