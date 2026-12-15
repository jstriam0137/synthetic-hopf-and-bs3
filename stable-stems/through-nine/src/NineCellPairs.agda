{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineCellPairs where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; suspFun; north; south; merid; congSuspEquiv)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; isConnectedSuspMap)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc)
open import StemSeven.PairCollapse using (inc; collapse; pair)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient; module BM; move-exp)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.EnhancedChain using (Enhanced)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.EtaPre using (module With)
open import StemSeven.Cyclic120 using (module Chart)
open import UnstableClient using (thirteen-seven; first; second-stem; fifth-stem; fourth-stem)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import StemSeven.LowExcision as Ex
import StemSeven.MiddleDegree as M

-- All three relative groups in dimension thirteen have 2-power
-- exponent. Only the middle pair sees a nonzero third stem.
private
  module Raise (n : ℕ) where
    X = S₊∙ (suc n)
    Y = S₊∙ (suc (suc n))
    E = suspMapπ'Hom {A = X} n

    identity : With.straight (idfun∙ X) ≡ idfun∙ Y
    identity i .fst north = north
    identity i .fst south = south
    identity i .fst (merid z j) = merid z j
    identity i .snd = refl

    abstract
      degree : (f : X →∙ X) → M.Degree n f 4 → M.Degree (suc n) (With.straight f) 4
      degree f (d , a , p) = d , a , cong ST.∣_∣₂ (With.to-normal f) ∙ cong (fst E) p
        ∙ homPresℤ· E ST.∣ idfun∙ X ∣₂ d
        ∙ cong (d ℤ[ π'Gr (suc n) Y ]·_) (cong ST.∣_∣₂ (sym (With.to-normal (idfun∙ X)) ∙ identity))

  A = S₊∙ 10
  H = π'Gr 12 A
  module B = GroupStr (snd H)
  positive : (x : fst H) (d : ℤ) → d ℤ[ H ]· x ≡ B.1g → pos (abs d) ℤ[ H ]· x ≡ B.1g
  positive x (pos _) p = p
  positive x (negsuc n) p = sym (GroupTheory.invInv H _)
    ∙ cong B.inv (sym (ℤ·-negsuc H n x) ∙ p) ∙ GroupTheory.inv1g H

  abstract
    degree-four : (f : A →∙ A) → M.Degree 9 f 4 → (x : fst H) →
      fst (π'∘∙Hom 12 f) x ≡ B.1g → pos 4 ℤ[ H ]· x ≡ B.1g
    degree-four f (d , a , p) x eq = cong (λ n → pos n ℤ[ H ]· x) (sym a)
      ∙ positive x d (sym (scale x) ∙ eq)
      where
      scale : (y : fst H) → fst (π'∘∙Hom 12 f) y ≡ d ℤ[ H ]· y
      scale = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
        T.rec (ST.squash₂ _ _) (λ { (β , q) →
          let by = With.At.by β A in
          cong (fst (π'∘∙Hom 12 f)) (sym (cong ST.∣_∣₂ q))
            ∙ cong (fst by) p ∙ homPresℤ· by ST.∣ idfun∙ A ∣₂ d
            ∙ cong (d ℤ[ H ]·_) (cong ST.∣_∣₂ (∘∙-idʳ (suspMap 11 β) ∙ q)) })
          (isConnectedSuc→isSurjection {n = 0}
            (isConnectedFunSubtr 1 5 _ (isConnectedSuspMap 11 8)) v)

  module Middle (u : S₊∙ 9 →∙ S₊∙ 9) (deg : M.Degree 8 u 4) where
    f = With.straight u
    module Z = Ex.On 8 8 (S₊∙ 9) (fst u) (sphereConnected 9)
    module E = Z.At 12 1 (4 , refl) (λ _ → isContr→isProp (fourth-stem 3) _ _)
    null : (z : typ Z.C) → fst f (collapse z) ≡ north
    null (P.inl tt) = refl
    null (P.inr x) j = merid x (~ j)
    null (P.push x i) j = merid (fst u x) (i ∧ ~ j)
    abstract
      kills : (x : fst E.G) → pos 4 ℤ[ H ]· fst E.send x ≡ B.1g
      kills = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
        degree-four f (Raise.degree 8 u deg) _ (cong ST.∣_∣₂
          (constantPointed≡ (f ∘∙ (Z.project ∘∙ v)) (funExt (null ∘ fst v))))

      four : Exponent 4 E.G
      four x = sym (GroupStr.·IdR (snd E.G) _)
        ∙ E.kernel _ (homPresℤ· E.send x (pos 4) ∙ kills x)

abstract
  lower : (u : S₊ 7 → S₊ 7) → Exponent 2 (π'Gr 12 (P.cofib∙ u))
  lower u x = E.kernel x (isContr→isProp (fifth-stem 1) _ _)
    where module E = Ex.On.At 6 6 (S₊∙ 7) u (sphereConnected 7) 12 2 (0 , refl)
                       (Chart.period 1 _ thirteen-seven)

  middle : (v : S₊∙ 7 →∙ S₊∙ 7) → M.Degree 6 v 4 →
    Exponent 4 (π'Gr 12 (P.cofib∙ (up 2 (fst v))))
  middle v d = Middle.four (With.straight (With.straight v))
    (Raise.degree 7 (With.straight v) (Raise.degree 6 v d))

  upper : (w : S₊ 11 → S₊ 11) → Exponent 4 (π'Gr 12 (P.cofib∙ w))
  upper w x = multiply E.G x 2 2 ∙ E.kernel _ (homPresℤ· E.send x (pos 2)
    ∙ Chart.period 1 E.H (first 9) _)
    where module E = Ex.On.At 10 10 (S₊∙ 11) w (sphereConnected 11) 12 2 (8 , refl)
                       (Chart.period 1 _ (second-stem 7))
