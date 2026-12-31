{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RhoResidues where

-- The integral bracket has exactly four members. They differ
-- by the multiples of 120ρ, so every member has the same two
-- odd components, independently of both nullhomotopies.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import StemThree.TwoPrimaryReadout using (multiply)

private module TodaScalarSlide where
  -- Sliding a degree into the middle of a Toda bracket. The assumptions
  -- concern only homotopy classes. In particular there is no choice of
  -- a nullhomotopy in this operation.
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import HigherStems.ScalarComposition using (degree; source-degree; pinchMultiple-class)
  import HigherStems.Toda as Toda
  import HigherStems.TodaNaturality as Natural
  import TodaLifting
  open ST using (∣_∣₂)

  module Right {n : ℕ} {C D : Pointed₀}
    (f : C →∙ D) (g g' : S₊∙ (suc n) →∙ C) (k l : ℕ) where
    private
      S = S₊∙ (suc n)
      d = degree n
      module Rebase = Natural.SameRightClass f g (d (k · l)) (d l ∘∙ d k)
        using (module Source; member)
      module Slide = TodaLifting.Right f g (d l) (d k) using (member)

      abstract
        factor : ∣ d (k · l) ∣₂ ≡ ∣ d l ∘∙ d k ∣₂
        factor = sym (pinchMultiple-class n (k · l) (idfun∙ S))
          ∙ multiply (π'Gr n S) ∣ idfun∙ S ∣₂ k l
          ∙ cong (pos k ℤ[ π'Gr n S ]·_) (pinchMultiple-class n l (idfun∙ S))
          ∙ sym (source-degree n k (d l))

    abstract
      send : pos l ℤ[ π'Gr n C ]· ∣ g ∣₂ ≡ ∣ g' ∣₂ →
        (x : Rebase.Source.Classes) → Rebase.Source.Member x → Toda.Bracket.Member f g' (d k) x
      send t x m = T.rec T.squash₁
        (λ p → subst (λ u → Toda.Bracket.Member f u (d k) x) p
          (Slide.member x (Rebase.member factor x m)))
        (Iso.fun ST.PathIdTrunc₀Iso (source-degree n l g ∙ t))

open import Cubical.Foundations.Equiv using (_≃_; secEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int using (pos; pos+)
open import Cubical.Data.Sigma using (Σ≡Prop; ≡-×)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; compGroupHom; makeIsGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import HigherStems.ScalarComposition using (source-degree) renaming (degree to degreeMap)
open import HigherStems.SuspendedDegree using (suspended-source-degree)
open import DyadicPowers using (dyadic; natural)
open import CyclicDyadic using (module Powers)
open import HopfWitnesses using (σ₄₆)
open import RhoChoice using (X; g; h; ρ; binary; sigma) renaming (member to given)
open import FifteenPrimary using (K; L; module Sphere)
open import RhoOrder using (long)
open import ThreeByThree using (send; Period)
import TodaArithmetic

import CyclicDyadic
import CyclicAxes
import FifteenOdd
import FifteenLongAxis as Axis
open IsGroupHom

private module Torsor = TodaArithmetic.Translation.For σ₄₆ g h using (module Q; module With)
private module Q = Torsor.Q
open Q.B.K public using (Candidate)
private
  module A = GroupStr (snd K)
  module B = GroupStr (snd L)
  module U = GroupStr (snd X)
  module S = Sphere
  q = Q.pre
  d = fst q ρ
  c : Candidate
  c = ρ , subst (λ u → u) (Q.B.agree ρ) given
  e = S.chart
  incl : GroupHom L (Stem.G 15 0)
  incl = fst , makeIsGroupHom (λ _ _ → refl)
  other : GroupHom L X
  other = compGroupHom ((λ l → A.1g , l) , makeIsGroupHom
    (λ l m → ≡-× (sym (A.·IdR _)) refl)) (GroupEquiv→GroupHom e)
  action = compGroupHom S.put q
  chart = Axis.marked binary long
  module M = CyclicAxes.With 30 0 (fst chart) using (module Map; i; j; left; right)
  module F = M.Map action using (evaluate)
  independent = Axis.independent binary long

  abstract
    post : (v : fst Q.R) → isInKer Q.post v
    post = ST.elim (λ _ → ST.isSetPathImplicit) sigma

    degree : (x : fst X) → fst q x ≡ pos 120 ℤ[ X ]· x
    degree = ST.elim (λ _ → ST.isSetPathImplicit) (suspended-source-degree 59 120)

    odd-period : (l : fst L) → Period 120 L l
    odd-period l = multiply L l 8 15 ∙ cong (pos 8 ℤ[ L ]·_)
      (Σ≡Prop (λ _ → T.squash₁) (homPresℤ· incl l (pos 15) ∙ FifteenOdd.exponent l))
      ∙ rUnitℤ· L (pos 8)

    factor : (x : fst X) → fst q x ≡ fst action (fst S.binary x)
    factor x = cong (fst q) (sym (secEq (fst e) x))
      ∙ cong (λ z → fst q (fst (fst e) z)) (≡-× (sym (A.·IdR k)) (sym (B.·IdL l)))
      ∙ pres· (snd (compGroupHom (GroupEquiv→GroupHom e) q)) (k , B.1g) (A.1g , l)
      ∙ cong (fst action k U.·_) (degree (fst other l) ∙ send {n = 120} other l (odd-period l))
      ∙ U.·IdR _
      where
      k : fst K
      k = fst S.binary x
      l : fst L
      l = fst S.complement x

    action-degree : (k : fst K) → fst action k ≡ fst S.put (pos 120 ℤ[ K ]· k)
    action-degree k = degree (fst S.put k) ∙ sym (homPresℤ· S.put k (pos 120))

    early : fst action M.left ≡ d
    early = cong (fst action) (Axis.first binary long) ∙ sym (factor ρ)

    late : fst action M.right ≡ U.1g
    late = cong (fst action) (snd chart) ∙ action-degree _
      ∙ cong (fst S.put) (multiply K _ 60 2 ∙ cong (pos 60 ℤ[ K ]·_)
        (Powers.read K 1 _ ∙ fst (snd independent)) ∙ rUnitℤ· K (pos 60)) ∙ pres1 (snd S.put)

    span : (v : fst X) → fst q v ≡ pos (M.i (fst S.binary v)) ℤ[ X ]· d
    span v = factor v ∙ F.evaluate k
      ∙ cong₂ U._·_ (cong (pos (M.i k) ℤ[ X ]·_) early)
        (cong (pos (M.j k) ℤ[ X ]·_) late ∙ rUnitℤ· X _) ∙ U.·IdR _
      where
      k : fst K
      k = fst S.binary v

    twice : dyadic X 1 d ≡ fst S.put (dyadic K 4 binary)
    twice = cong (dyadic X 1) (factor ρ ∙ action-degree binary)
      ∙ sym (natural S.put 1 _) ∙ cong (fst S.put)
        (sym (Powers.read K 1 _) ∙ sym (multiply K binary 2 120)
          ∙ cong (λ i → i ℤ[ K ]· binary) (pos+ 16 224) ∙ distrℤ· K binary (pos 16) (pos 224)
          ∙ cong₂ A._·_ (Powers.read K 4 binary)
            (multiply K binary 7 32 ∙ cong (pos 7 ℤ[ K ]·_)
              (Powers.read K 5 binary ∙ fst independent) ∙ rUnitℤ· K (pos 7)) ∙ A.·IdR _)

    four : dyadic X 2 d ≡ U.1g
    four = cong (dyadic X 1) twice ∙ sym (natural S.put 1 _)
      ∙ cong (fst S.put) (fst independent) ∙ pres1 (snd S.put)

    survives : ¬ (dyadic X 1 d ≡ U.1g)
    survives p = long (sym (cong fst (retEq (fst e) (dyadic K 4 binary , B.1g)))
      ∙ cong (fst S.binary) (sym twice ∙ p) ∙ pres1 (snd S.binary))

  module J = CyclicDyadic.At 1 2 refl using (module Into; C; classify; middle; one; period)
  module H = J.Into {X} d four using (f; first; mark)
  module V = GroupStr (snd J.C) using (1g)
  abstract
    faithful : isInjective H.f
    faithful x p = Powers.reduce J.C H.f 2 x (λ y t a → cases y t (J.classify y a)) p (J.period x)
      where
      cases : (y : fst J.C) → isInKer H.f y → (y ≡ V.1g) ⊎ (y ≡ J.middle) → y ≡ V.1g
      cases y t (inl z) = z
      cases y t (inr z) = Empty.rec (survives (sym H.mark ∙ cong (fst H.f) (sym z) ∙ t))

    indices : (v : fst X) → Σ[ i ∈ Fin 4 ] fst H.f i ≡ fst q v
    indices v = pos j ℤ[ J.C ]· J.one , homPresℤ· H.f J.one (pos j)
      ∙ cong (pos j ℤ[ X ]·_) H.first ∙ sym (span v)
      where
      j : ℕ
      j = M.i (fst S.binary v)

    preimage : (i : Fin 4) → Σ[ v ∈ fst X ] fst q v ≡ fst H.f i
    preimage i = pos (fst i) ℤ[ X ]· ρ , homPresℤ· q ρ (pos (fst i))

  module Result = Torsor.With c post (fst H.f) indices preimage (isInjective→isMono H.f faithful)
    using (chart)
  module Odd = Q.Read S.complement
    (λ x → cong (fst S.complement) (degree x) ∙ homPresℤ· S.complement x (pos 120) ∙ odd-period _)
    (λ v → cong (fst S.complement) (post v) ∙ pres1 (snd S.complement))

members : Fin 4 ≃ Candidate
members = Result.chart

abstract
  exponent : (v : fst X) → Period 480 X v
  exponent v = multiply X v 4 120 ∙ cong (pos 4 ℤ[ X ]·_) (sym (degree v))
    ∙ Powers.read X 2 (fst q v) ∙ cong (dyadic X 2) (sym (snd (indices v)))
    ∙ sym (natural H.f 2 (fst (indices v))) ∙ cong (fst H.f) (J.period _)
    ∙ pres1 (snd H.f)

  formula : (i : Fin 4) → fst (fst members i) ≡
    (pos (fst i) ℤ[ X ]· (pos 120 ℤ[ X ]· ρ)) U.· ρ
  formula i = cong (U._· ρ) (cong (pos (fst i) ℤ[ X ]·_) (degree ρ))

  odd : (y : Candidate) → fst Sphere.complement (fst y) ≡ fst Sphere.complement ρ
  odd y = Odd.independent y c

-- Slide the remaining degree into the middle. These two smaller
-- brackets classify exactly the residues 160ρ and 96ρ, respectively.
module Three where
  middle = g ∘∙ degreeMap 59 40
  module Residues = TodaArithmetic.Residue.At σ₄₆ middle 3 53
  private module Slide = TodaScalarSlide.Right σ₄₆ g middle 3 40 using (send)
  private
    origin : Residues.Q.B.K.Candidate
    origin = ρ , Slide.send (sym (source-degree 59 40 g)) ρ (snd c)
  open Residues.Of exponent post origin public using (residue; exact; torsion; member; unique)

module Five where
  middle = g ∘∙ degreeMap 59 24
  module Residues = TodaArithmetic.Residue.At σ₄₆ middle 5 19
  private module Slide = TodaScalarSlide.Right σ₄₆ g middle 5 24 using (send)
  private
    origin : Residues.Q.B.K.Candidate
    origin = ρ , Slide.send (sym (source-degree 59 24 g)) ρ (snd c)
  open Residues.Of exponent post origin public using (residue; exact; torsion; member; unique)

-- Integral recombination. The three idempotents 225, 160 and 96
-- are 1 on their designated factors and 0 on both others.
private
  abstract
    binary-torsion : dyadic X 5 (pos 225 ℤ[ X ]· ρ) ≡ U.1g
    binary-torsion = sym (Powers.read X 5 _) ∙ Powers.commute X 32 225 ρ
      ∙ multiply X _ 15 15 ∙ cong (pos 15 ℤ[ X ]·_)
        (sym (multiply X ρ 15 32) ∙ exponent ρ) ∙ rUnitℤ· X (pos 15)

    binary-id : pos 225 ℤ[ K ]· binary ≡ binary
    binary-id = cong (binary A.·_) (multiply K binary 7 32 ∙ cong (pos 7 ℤ[ K ]·_)
      (Powers.read K 5 binary ∙ fst independent) ∙ rUnitℤ· K (pos 7)) ∙ A.·IdR _

abstract
  binary-part : pos 225 ℤ[ X ]· ρ ≡ fst S.put binary
  binary-part = sym (S.read (pos 225 ℤ[ X ]· ρ) T.∣ 5 , binary-torsion ∣₁)
    ∙ cong (fst S.put) (homPresℤ· S.binary ρ (pos 225) ∙ binary-id)

  integral : ρ ≡ fst S.put binary U.· (Three.residue U.· Five.residue)
  integral = sym (U.·IdR ρ) ∙ cong (ρ U.·_) (sym (exponent ρ))
    ∙ cong (λ n → n ℤ[ X ]· ρ) (pos+ 225 256) ∙ distrℤ· X ρ (pos 225) (pos 256)
    ∙ cong₂ U._·_ binary-part (cong (λ n → n ℤ[ X ]· ρ) (pos+ 160 96)
        ∙ distrℤ· X ρ (pos 160) (pos 96))
