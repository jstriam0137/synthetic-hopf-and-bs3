{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenFifthMono where

-- E₅ is monic on the sixteenth diagonal. The essential input is the
-- nonvanishing of H₆ on the next diagonal, forced by W₁₂η ≠ 0.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module BinaryRimBoundary where
  -- For an exact sequence X → Y → A → B, with Y of order 2, a
  -- negative vanishing test on X → Y kills the entire boundary.
  -- Decidable equality on A suffices, even if no lift has been chosen.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Relation.Nullary using (¬_; Discrete; yes; no)
  open import Cubical.Data.Unit using (tt)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
  open IsGroupHom

  module At {X Y A B : Group₀} (c : GroupEquiv (ℤGroup/ 2) Y)
      (dec : Discrete (fst A))
      (H : GroupHom X Y) (P : GroupHom Y A) (E : GroupHom A B)
      (following : (x : fst X) → isInKer P (fst H x))
      (previous : (a : fst A) → isInKer E a → isInIm P a)
      (nz : ¬ ((x : fst X) → isInKer H x)) where
    private
      module A₀ = GroupStr (snd A)
      module Y₀ = GroupStr (snd Y)
      g = fst (fst c)
      mark = g (1 , tt)
      base : isInKer P (g (0 , tt))
      base = cong (fst P) (pres1 (snd c)) ∙ pres1 (snd P)
      test : ¬ isInKer P mark → (y : fst Y) → isInKer P y → y ≡ Y₀.1g
      test fail y = subst (λ u → isInKer P u → u ≡ Y₀.1g) (secEq (fst c) y)
        (ℤ/2-elim {A = λ i → isInKer P (g i) → g i ≡ Y₀.1g}
          (λ _ → pres1 (snd c)) (λ e → Empty.rec (fail e)) (invEq (fst c) y))
      resolved : isInKer P mark
      resolved with dec (fst P mark) A₀.1g
      ... | yes e = e
      ... | no f = Empty.rec (nz λ x → test f (fst H x) (following x))

    abstract
      zero : (y : fst Y) → isInKer P y
      zero y = subst (isInKer P) (secEq (fst c) y)
        (ℤ/2-elim {A = λ i → isInKer P (g i)} base resolved (invEq (fst c) y))

      injective : isInjective E
      injective x t = T.rec (A₀.is-set _ _) (λ { (y , p) → sym p ∙ zero y }) (previous x t)

private module OddKernelSquare where
  -- A composite of two maps killed by suspension is zero in the
  -- James fibre. If the comparison kernel has odd exponent, the
  -- composite itself vanishes for a binary right factor.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π'; π'-comm)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (inverse)
  open import ThreeByThree using (send; Period)
  import DivisibleKernelImage
  import DoubleSuspensionBoundary
  import LoopHopf
  import SquareOrder
  import CriticalEleven
  open ST using (∣_∣₂)
  open IsGroupHom

  module Along {X Y : Pointed₀} (h : X →∙ Ω Y) (j : S₊∙ 6 →∙ fiber∙ h) where
    private module B = DoubleSuspensionBoundary.On h

    abstract
      kill : {m n : ℕ} (a : S₊∙ (suc m) →∙ S₊∙ (suc n)) →
        ∣ suspMap m a ∣₂ ≡ 1π' (suc (suc m)) →
        (w : S₊∙ (suc n) →∙ S₊∙ 6) →
        isInIm (B.δ n) ∣ j ∘∙ w ∣₂ →
        isInKer (π'∘∙Hom m j) ∣ w ∘∙ a ∣₂
      kill {m} {n} a gone w = T.rec (ST.squash₂ _ _) (λ { (z , p) →
        cong ∣_∣₂ (sym (∘∙-assoc j w a)) ∙ cong (ST.map (_∘∙ a)) (sym p)
        ∙ sym (B.natural a z) ∙ cong (fst (B.δ m)) (clear z) ∙ pres1 (snd (B.δ m)) })
        where
        clear : (z : π' (suc (suc (suc n))) Y) →
          isInKer (DoubleSuspensionBoundary.With.pre a Y) z
        clear = ST.elim (λ _ → ST.isSetPathImplicit) λ z →
          cong (fst (π'∘∙Hom (suc (suc m)) z))
            (cong (fst (suspMapπ'Hom {A = S₊∙ (suc (suc n))} (suc m))) gone
            ∙ pres1 (snd (suspMapπ'Hom {A = S₊∙ (suc (suc n))} (suc m))))
          ∙ pres1 (snd (π'∘∙Hom (suc (suc m)) z))

  module L = LoopHopf.Between (S₊∙ 6) (S₊∙ 12)
  A = π'Gr 20 (S₊∙ 6)
  module W = CriticalEleven.Square

  module On (h : L.James) (j : S₊∙ 6 →∙ fiber∙ h)
      (triangle : (x : typ (S₊∙ 6)) → fst (fst j x) ≡ fst L.σ x) where
    private
      module B = DoubleSuspensionBoundary.On h
      module P = L.With h j triangle 10
      module G = π'LES j
      i = π'∘∙Hom 20 j
      module D = GroupStr (snd A)
      Z = π'Gr 20 G.fib

    abstract
      kill : ((x : fst A) → Period 60 A x) →
        ((x : fst Z) → T.∥ Σ[ v ∈ fst Z ] pos 2 ℤ[ Z ]· v ≡ x ∥₁) →
        (w : S₊∙ 11 →∙ S₊∙ 6) → ∣ suspMap 10 w ∣₂ ≡ 1π' 12 →
        ∣ w ∘∙ W.w ∣₂ ≡ 1π' 21
      kill bound half w t =
        sym (snd (inverse 2 15 1 7 refl) A ∣ w ∘∙ W.w ∣₂ two)
        ∙ D.·IdR _ ∙ K.kernel _ inclusion
        where
        half-ker : (x : fst A) → isInKer i x →
          T.∥ Σ[ y ∈ fst A ] isInKer i y × (pos 2 ℤ[ A ]· y ≡ x) ∥₁
        half-ker x e = T.rec T.squash₁ (λ { (v , q) → T.map
          (λ { (u , r) → fst (G.fib→A 20) u , G.Im-fib→A⊂Ker-A→B 20 _ T.∣ u , refl ∣₁ ,
            sym (homPresℤ· (G.fib→A 20) u (pos 2)) ∙ cong (fst (G.fib→A 20)) r ∙ q })
            (half v) }) (G.Ker-A→B⊂Im-fib→A 20 x e)
        module K = DivisibleKernelImage.At (π'-comm 19 {A = S₊∙ 6}) i half-ker 15 2 bound
        inclusion : isInKer i ∣ w ∘∙ W.w ∣₂
        inclusion = Along.kill h j W.w W.square-suspends-to-zero w (B.exact 10 _
          (P.lower ∣ w ∣₂ ∙ cong (fst (L.Source.down 10)) t ∙ pres1 (snd (L.Source.down 10))))
        two : Period 2 A ∣ w ∘∙ W.w ∣₂
        two = send {n = 2} (π'∘∙Hom 20 w) W.square (SquareOrder.OddSquare.On.twice 8 50 refl)

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Data.Sigma.Properties using (discreteΣ)
open import Cubical.Relation.Nullary using (¬_; Discrete; EquivPresDiscrete)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import StableStems.ClassicalLow using (first-at-one)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SevenRestriction using (encode; u; letter; one)
open import LoopExtension using (module R)
open import ElevenLoopRim using (η)
open import SixteenRimForce using (module L)
open import SixteenSixExact using (A₅; E₅)
open import SixteenLowCharts using (twenty-one-five)
import StemSeven.EtaPre as Pre
import ElevenHighKernel
import ZetaTail
import ZetaDescent
import TwelfthUpper
import TwelfthUpperCharts
import TwelfthStable
import TwelfthLoopTest
import LoopCorrection
import ElevenLoopTests
import ElevenLoopDouble
import SixteenRimForce

import FifteenSixIntegral
import FiveDouble
import SixBinaryHalves
import FibreCohomology
import NineJamesDetection
import SixJames
import SixteenSixDouble

import SixteenFromFive
open ST using (∣_∣₂)
open IsGroupHom

module Rim where
  module U = TwelfthUpperCharts.At TwelfthStable.nonzero
  module Twelve = TwelfthUpper.Diagram.Twelve
  module A = L.Target
  pre = Pre.With.At.by (η 18) (S₊∙ 11)
  abstract
    dead : ∣ R.W.w ∘∙ η 18 ∣₂ ≡ 1π' 22
    dead = sym (cong (fst ElevenHighKernel.El.attaching) (first-at-one 18))
      ∙ ZetaTail.eleven-square

    low : (x : π' 22 (S₊∙ 11)) → isInKer pre x
    low x = T.rec (ST.squash₂ _ _) (λ { (v , t) → cong (fst pre) (sym t) ∙ clear v })
      (ZetaDescent.onto-ten x)
      where
      clear : (v : π' 21 (S₊∙ 10)) → isInKer pre (fst ElevenHighKernel.E₁₀ v)
      clear = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
        cong ∣_∣₂ (sym (suspend-composite-at 20 21 v (η 18))) ∙ TwelfthStable.zero ∣ v ∘∙ η 18 ∣₂

    high : ¬ ((x : π' 23 (S₊∙ 12)) → isInKer (Pre.With.At.by (η 19) (S₊∙ 12)) x)
    high all = TwelfthStable.nonzero (cong (fst Twelve.Current.attaching) (first-at-one 20)
      ∙ all ∣ Twelve.J.W.w ∣₂)

    source : ¬ (fst (A.down 21) U.generator ≡ 1π' 22)
    source p = U.nonzero (sym (Iso.sec (fst (A.adj 21)) _) ∙ cong (fst (A.up 21)) p
      ∙ pres1 (snd (A.up 21)))

    onto : isSurjective (π'∘∙Hom 21 LoopCorrection.test)
    onto = ElevenLoopTests.onto TwelfthLoopTest.binary (fst (A.down 21) U.generator)
      source TwelfthLoopTest.test (TwelfthLoopTest.injective TwelfthStable.zero)

    detect : SixteenRimForce.Detect
    detect = ElevenLoopDouble.nonzero dead low high U.exponent onto

  module Cup = SixBinaryHalves.Cup
  module Over (h : Cup.James) (p : Cup.Agreement encode u h) where
    module J = SixBinaryHalves.On h p
    module X = OddKernelSquare.On h J.D.j (λ _ → refl)
    abstract
      kill : (w : S₊∙ 11 →∙ S₊∙ 6) → ∣ w ∘∙ R.W.w ∣₂ ≡ 1π' 21
      kill w = X.kill (FifteenSixIntegral.With.exponent FiveDouble.division)
        (NineJamesDetection.For.halves J.G.fib (isConnectedSubtr 4 13 J.I₀.connected) 18
          (λ a t → FibreCohomology.down a 21 (J.high a t))) w (SixteenSixDouble.Section.zero w)

  abstract
    clear : (w : S₊∙ 11 →∙ S₊∙ 6) → ∣ w ∘∙ R.W.w ∣₂ ≡ 1π' 21
    clear w = T.rec (ST.squash₂ _ _) (λ a → Over.kill (fst a) (snd a) w)
      (Cup.extension encode one u letter)

    discrete : Discrete (fst A₅)
    discrete = EquivPresDiscrete (fst twenty-one-five) (discreteΣ discreteFin (λ _ → discreteFin))

open Rim using (module U; detect; clear; discrete)

module At (h : SixJames.James) (p : SixJames.Agreement h) where
  private module J = SixteenSixExact.On.Next h p

  abstract
    nonzero : ¬ ((x : π' 23 (S₊∙ 6)) → isInKer (L.H h 21) x)
    nonzero z = T.rec Empty.isProp⊥ (λ { (w , q) →
      SixteenRimForce.At.nonzero h w q detect (clear w) z }) (SixteenSixDouble.On.exists h p)

  private module B = BinaryRimBoundary.At U.eleven discrete (L.H h 21) J.boundary E₅ J.following J.previous nonzero

  abstract
    surjective : isSurjective (L.H h 21)
    surjective y = J.hit y (B.zero y)

    injects : isInjective E₅
    injects = B.injective

abstract
  injective : isInjective E₅
  injective x t = T.rec (ST.squash₂ _ _) (λ { (h , p) → At.injects h p x t }) SixJames.extension

module Charts = SixteenFromFive.Given injective
open Charts public using (twenty-two-six; twenty-three-seven; twenty-four-eight)
