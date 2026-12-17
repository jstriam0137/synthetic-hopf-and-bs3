{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesTwoInjective where

-- E : π₁₂(S²) → π₁₃(S³) is injective. The two summands of the
-- quaternionic chart lift by different mechanisms. The James
-- comparison through degree fifteen controls the second fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; bot□)
import Cubical.Algebra.Group.DirProd
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isSurjective; isInjective; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.FourthStem using (q; chart)
open import StemSeven.CircleExponents using (Exponent)
open import MuClassification using (twelve-three; twelve-two; K; C₂)
open import SevenFibreHopf using (module Adj)
open import UnstableClient using (module Q; thirteen-seven)
open import CayleyDicksonPointedProjection using (projection-pointed)
import StemSeven.JamesCoordinates as Coordinate
import StemSeven.RimRunJames as Pairs
import MarkedSixth
import FiveCoextensionNu as Square
import FiveClassification as Five
import NineJamesFour as Four
import JamesTest
import JamesRimPrimaryLift as Stage
import JamesColumnFourteen as Column
import JamesTwoCellLift as Cell
import JamesTwoQuaternion as Top

open IsGroupHom
E₂ = suspMapπ'Hom {A = S₊∙ 2} 11
private
  module A = Adj (S₊∙ 2) 11
  module B = Adj (S₊∙ 4) 12
  module C = Coordinate.On q chart 11
  module S = Square.For (fst (suspMap 6 projection-pointed))
  R = π'Gr 12 (S₊∙ 7)
  module D = GroupStr (snd R)
  e = fst thirteen-seven
  V = π'Gr 12 (Ω (S₊∙ 5))
  module V = GroupStr (snd V)
  entry = π'∘∙Hom 12 (toSuspPointed (S₊∙ 4))
  read = π'∘∙Hom 12 Stage.read-word

  abstract
    binary : (G : Group₀) → T.∥ GroupEquiv K G ∥₁ → Exponent 2 G
    binary G s x = T.rec (GroupStr.is-set (snd G) _ _)
      (λ a → Four.Mark.exponent G (fst (fst a) ((1 , tt) , (0 , tt))) (a , refl) x) s

    injective₃ : isInjective C.E
    injective₃ x p = C.injective x (cong (fst C.∂) p ∙ pres1 (snd C.∂))

    nonzero : ¬ (ST.∣ S.a ∣₂ ≡ D.1g)
    nonzero p = fzero≠fone {k = 0} (sym (retEq f (0 , tt))
      ∙ cong (invEq f) (pres1 (snd MarkedSixth.bottom) ∙ sym (pres1 (snd E))
        ∙ cong (fst E) (sym p) ∙ cong ST.∣_∣₂ S.marked ∙ sym MarkedSixth.bottom-at-one)
      ∙ retEq f (1 , tt))
      where
      f : fst C₂ ≃ π' 14 (S₊∙ 8)
      f = fst MarkedSixth.bottom
      E : Cubical.Algebra.Group.Morphisms.GroupHom R (π'Gr 13 (S₊∙ 8))
      E = suspMapπ'Hom {A = S₊∙ 7} 12

    generator : fst e (1 , tt) ≡ ST.∣ S.a ∣₂
    generator = cong (fst e) (sym (one (invEq e ST.∣ S.a ∣₂) (secEq e ST.∣ S.a ∣₂)))
      ∙ secEq e ST.∣ S.a ∣₂
      where
      one : (b : fst C₂) → fst e b ≡ ST.∣ S.a ∣₂ → b ≡ (1 , tt)
      one = ℤ/2-elim {A = λ b → fst e b ≡ ST.∣ S.a ∣₂ → b ≡ (1 , tt)}
        (λ r → Empty.rec (nonzero (sym r ∙ pres1 (snd thirteen-seven)))) (λ _ → refl)

  module Lifted = Cell.AtDegree.Given 10 (binary C.D₃ twelve-three) injective₃

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module M = Column.On h p
  module F = M.F
  module U = M.G
  private
    module L = Top.On.For h p (fst (suspMap 6 projection-pointed))
    H = F.A→B 12
    abstract
      over : (z : π' 13 Stage.stage) →
        fst H (fst read z) ≡ fst entry (fst (Stage.Q.A→B 12) z)
      over = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
        (sym (∘∙-assoc h Stage.read-word u) ∙ cong (_∘∙ u) p
          ∙ ∘∙-assoc (toSuspPointed (S₊∙ 4)) Stage.collapse u)

      second : (x : fst C.D₃) → isInIm H (fst entry (fst C.E x))
      second x = T.map (λ { (z , r) → fst read z , over z ∙ cong (fst entry) r }) (Lifted.hit x)

      first : (x : fst R) → isInIm H (fst entry (fst (Q.post 11) x))
      first x = subst (isInIm H) (cong (λ y → fst entry (fst (Q.post 11) y)) (secEq e x))
        (cases (invEq e x))
        where
        u : fst C₂ → fst V
        u i = fst entry (fst (Q.post 11) (fst e i))
        at-zero : isInIm H (u (0 , tt))
        at-zero = T.∣ 1π' 13 , pres1 (snd H) ∙ sym (cong (fst entry)
          (cong (fst (Q.post 11)) (pres1 (snd thirteen-seven)) ∙ pres1 (snd (Q.post 11)))
          ∙ pres1 (snd entry)) ∣₁
        at-one : isInIm H (u (1 , tt))
        at-one = subst (isInIm H)
          (cong ST.∣_∣₂ (∘∙-assoc (toSuspPointed (S₊∙ 4)) q S.a)
            ∙ cong (λ y → fst entry (fst (Q.post 11) y)) (sym generator))
          (L.hits (toSuspPointed (S₊∙ 4) ∘∙ q))
        cases : (i : fst C₂) → isInIm H (u i)
        cases = ℤ/2-elim {A = λ i → isInIm H (u i)} at-zero at-one

      total : (v : fst Five.A₄) → isInIm H (fst entry v)
      total v = T.rec2 T.squash₁ (λ { (a , r) (b , s) →
        T.∣ GroupStr._·_ (snd (π'Gr 12 (Ω (S₊∙ 3)))) a b , pres· (snd H) a b
          ∙ cong₂ V._·_ r s ∙ sym (pres· (snd entry) (fst (Q.post 11) x) (fst C.E y))
          ∙ cong (fst entry) (sym (Q.formula 11 x y) ∙ secEq split v) ∣₁ }) (first x) (second y)
        where
        split : fst (Cubical.Algebra.Group.DirProd.DirProd R C.D₃) ≃ fst Five.A₄
        split = fst (Q.splitting 11)
        x : fst R
        x = fst (invEq split v)
        y : fst C.D₃
        y = snd (invEq split v)

      agree : (v : fst Five.A₄) → fst Five.E₄ v ≡ fst B.up (fst entry v)
      agree = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂ (bot□ {A = S₊∙ 4} 12 u)

  abstract
    onto : isSurjective (F.A→B 12)
    onto y = T.rec T.squash₁ (λ { (v , r) → subst (isInIm H)
      (sym (Iso.ret (fst B.adj) (fst entry v)) ∙ cong (fst B.down) (sym (agree v) ∙ r)
        ∙ Iso.ret (fst B.adj) y) (total v) }) (Five.onto (fst B.up y))

    faithful : isInjective (F.fib→A 11)
    faithful x r = T.rec (ST.squash₂ _ _) (λ { (y , e) → sym e
      ∙ F.Im-A→B⊂Ker-B→fib 11 y (onto y) }) (F.Ker-fib→A⊂Im-B→fib 11 x r)

    triangle : (x : fst Column.BottomTwelve) →
      fst A.up (fst (F.fib→A 11) (fst (U.A→B 11) x)) ≡ fst E₂ x
    triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
      (cong (Iso.fun (Cubical.Homotopy.Group.SuspensionMap.botᵣIso {A = S₊∙ 2} 12))
        (→∙Homogeneous≡ (isHomogeneousPath _ _) refl) ∙ sym (bot□ {A = S₊∙ 2} 11 f))

    injective : isInjective E₂
    injective x r = M.injective₁₂ (binary Column.BottomTwelve twelve-two) x
      (faithful (fst (U.A→B 11) x) (sym (Iso.ret (fst A.adj) (fst (F.fib→A 11) (fst (U.A→B 11) x)))
        ∙ cong (fst A.down) (triangle x ∙ r) ∙ pres1 (snd A.down)))

abstract
  injective : isInjective E₂
  injective = T.rec (isPropIsInjective E₂) (λ { (h , p) → On.injective h p }) Pairs.extension
