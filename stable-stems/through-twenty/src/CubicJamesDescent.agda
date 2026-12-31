{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicJamesDescent where

-- A ternary detector on J₂(S⁴) descends through the James reader
-- whenever it vanishes on the suspended products from degree eleven.
-- Separate the 3-power in the exponent from the complementary factor.
open import Cubical.Data.Nat using (ℕ; _+_; _·_)
open import PrimaryHeight using (cancel)
open import RelativeMultiple using (Divisible; Killed)
import TorsionLifts
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Inverse; inverse; module Torsion)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import FifthCubicFibre
open import StemSeven.JamesReading using (module M)
open import StemThree.TwoPrimaryReadout using (multiply)
open import FifthCubicInvariant using (James; Agreement; exists)
import FifthCubicBridge
import EtaAdjointBoundary
import StemSeven.EtaPre as P
open IsGroupHom
open S using (∣_∣₂)

module Degree (n : ℕ) where
  J₂ = π'Gr (3 + n) M.stage
  module V = M.InDegree (3 + n)
  K = π'Gr (2 + n) (S₊∙ 10)
  A = π'Gr (5 + n) (S₊∙ 13)
  Z₀ = S₊∙ (3 + n) →∙ S₊∙ 10
  E = compGroupHom (suspMapπ'Hom {A = S₊∙ 10} (2 + n)) (compGroupHom
    (suspMapπ'Hom {A = S₊∙ 11} (3 + n)) (suspMapπ'Hom {A = S₊∙ 12} (4 + n)))
  Cover : ℕ → Type₀
  Cover m = (h : James) (a : Agreement h) (s : FifthCubicFibre.Over h)
    (t : FifthCubicBridge.On.Base h a s) → Divisible m (FifthCubicBridge.On.By.D h a s t)

  private
    id₁₃ : π' 13 (S₊∙ 13)
    id₁₃ = ∣ idfun∙ _ ∣₂

    abstract
      to-kernel : (x : fst J₂) → isInKer V.realize x → isInKer (π'∘∙Hom (3 + n) M.read) x
      to-kernel x r = isoFunInjective (fst V.adj) (fst (π'∘∙Hom (3 + n) M.read) x)
        (1π' (4 + n)) (r ∙ sym (pres1 (snd V.adj)))

  -- The product correction may be supplied only up to a unit at three.
  module Through (room : ℕ) (fits : room + (4 + n) ≡ 25)
    (q : ℕ) (invert : Inverse 3 q)
    (onto : (v : fst A) → isInIm E (pos q ℤ[ A ]· v))
    (d m : ℕ) (unit : Inverse 3 d) (divide : Cover m)
    (finite : Killed (d · m) K) {Z : Group₀} (f : GroupHom J₂ Z)
    (small : (x : fst J₂) → pos 3 ℤ[ Z ]· fst f x ≡ GroupStr.1g (snd Z))
    (products : (z : Z₀) (u : π' 11 M.stage) → isInKer f (fst (P.With.At.by z M.stage) u)) where
    private
      module C = GroupStr (snd Z)
      module D = GroupStr (snd J₂)

      module On (h : James) (a : Agreement h) (s : FifthCubicFibre.Over h)
        (t : FifthCubicBridge.On.Base h a s) where
        module B = FifthCubicBridge.On.By h a s t
        module F = B.F
        module L = EtaAdjointBoundary.On h
        j = B.j
        b = π'∘∙Hom (3 + n) j
        H = π'Gr (3 + n) F.fib
        module X = GroupStr (snd H)
        c = fst (L.δ 10) id₁₃

        abstract
          agree : (x y : fst J₂) → fst b x ≡ fst b y → isInKer f y → isInKer f x
          agree x y p k = sym (C.·IdR _) ∙ cong (fst f x C.·_)
            (sym (presinv (snd f) y ∙ cong C.inv k ∙ GroupTheory.inv1g Z))
            ∙ sym (pres· (snd f) x (D.inv y))
            ∙ T.rec (C.is-set _ _) (λ { (v , r) → sym (cong (fst f) r)
              ∙ homPresℤ· f v (pos 3) ∙ small v })
              (TorsionLifts.kernel b 3 (B.J.divides-range n room fits) (x D.· D.inv y) (pres· (snd b) x (D.inv y)
                ∙ cong₂ X._·_ p (presinv (snd b) y) ∙ X.·InvR _))

          raised : (z : Z₀) → fst (L.δ (3 + n)) (fst E ∣ z ∣₂) ≡ fst (P.With.At.by z F.fib) c
          raised z = cong (fst (L.δ (3 + n))) (cong ∣_∣₂ (sym (∘∙-idʳ _))) ∙ L.natural z id₁₃

          hit : (z : Z₀) (v : fst B.H) →
            pos (d · m) ℤ[ H ]· fst (P.With.At.by z F.fib) v ≡ 1π' (4 + n)
          hit z = S.elim (λ _ → S.isSetPathImplicit) λ u →
            let g = π'∘∙Hom (3 + n) u
                suspension = suspMapπ'Hom {A = S₊∙ 10} (2 + n)
            in sym (homPresℤ· g (fst suspension ∣ z ∣₂) (pos (d · m)))
              ∙ cong (fst g) (sym (homPresℤ· suspension ∣ z ∣₂ (pos (d · m)))
                ∙ cong (fst suspension) (finite ∣ z ∣₂) ∙ pres1 (snd suspension))
              ∙ pres1 (snd g)

        module Test (z : Z₀) where
          l = P.With.At.by z M.stage
          r = P.With.At.by z F.fib
          module R = GroupStr (snd B.H)
          abstract
            discard : (v : fst B.H) →
              pos d ℤ[ H ]· fst r (c R.· R.inv (pos m ℤ[ B.H ]· v)) ≡ pos d ℤ[ H ]· fst r c
            discard v = cong (pos d ℤ[ H ]·_) (pres· (snd r) c _
              ∙ cong (fst r c X.·_) (presinv (snd r) _ ∙ cong X.inv (homPresℤ· r v (pos m))))
              ∙ pres· (snd scale) (fst r c) _
              ∙ cong (fst scale (fst r c) X.·_) (presinv (snd scale) _
                  ∙ cong X.inv (sym (multiply H (fst r v) d m) ∙ hit z v) ∙ GroupTheory.inv1g H)
              ∙ X.·IdR _
              where
              scale : GroupHom H H
              scale = Torsion.scale H (π'-comm (2 + n) {A = F.fib}) d

            test : (x : fst J₂) → fst (L.δ (3 + n)) (fst E ∣ z ∣₂) ≡ fst b x → isInKer f x
            test x p = T.rec (C.is-set _ _) (λ { (u , v , q) →
              sym (snd unit Z (fst f x) (small x))
              ∙ cong (pos (fst unit) ℤ[ Z ]·_) (sym (homPresℤ· f x (pos d))
                ∙ agree (pos d ℤ[ J₂ ]· x) (pos d ℤ[ J₂ ]· fst l u)
                  (homPresℤ· b x (pos d)
                    ∙ cong (pos d ℤ[ H ]·_) (sym p ∙ raised z)
                    ∙ sym (discard v)
                    ∙ cong (pos d ℤ[ H ]·_) (sym (P.With.commute z j u ∙ cong (fst r) q))
                    ∙ sym (homPresℤ· b (fst l u) (pos d)))
                  (homPresℤ· f (fst l u) (pos d) ∙ cong (pos d ℤ[ Z ]·_) (products z u)
                    ∙ rUnitℤ· Z (pos d)))
              ∙ rUnitℤ· Z (pos (fst unit)) }) (B.cokernel-at m (divide h a s t) c)

        abstract
          descend : (x : fst J₂) → isInKer V.realize x → isInKer f x
          descend x k = T.rec (C.is-set _ _) (λ { (v , p) →
            T.rec (C.is-set _ _) (λ { (z , u) → cancel {Z} 3 q invert _ (small x)
              (sym (homPresℤ· f x (pos q)) ∙ all z (cong (fst (L.δ (3 + n))) u
                ∙ homPresℤ· (L.δ (3 + n)) v (pos q) ∙ cong (pos q ℤ[ H ]·_) p
                ∙ sym (homPresℤ· b x (pos q)))) }) (onto v) })
            (L.exact (3 + n) (fst b x) (B.same (3 + n) x ∙ to-kernel x k))
            where
            all : (z : fst K) → fst (L.δ (3 + n)) (fst E z) ≡ fst b (pos q ℤ[ J₂ ]· x) → isInKer f (pos q ℤ[ J₂ ]· x)
            all = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → C.is-set _ _)) λ z → Test.test z (pos q ℤ[ J₂ ]· x)

    abstract
      descend : (x : fst J₂) → isInKer V.realize x → isInKer f x
      descend x k = T.rec (C.is-set _ _) (λ { (h , a) → T.rec (C.is-set _ _)
        (λ { (s , t) → On.descend h a s t x k }) (FifthCubicBridge.On.marked h a) }) exists

  module By (room : ℕ) (fits : room + (4 + n) ≡ 22) (onto : isSurjective E)
    (d m : ℕ) (unit : Inverse 3 d) (divide : Cover m)
    (finite : Killed (d · m) K) {Z : Group₀} (f : GroupHom J₂ Z)
    (small : (x : fst J₂) → pos 3 ℤ[ Z ]· fst f x ≡ GroupStr.1g (snd Z))
    (products : (z : Z₀) (u : π' 11 M.stage) → isInKer f (fst (P.With.At.by z M.stage) u)) =
    Through (3 + room) (cong (3 +_) fits) 1 (inverse 3 1 1 0 refl)
      (λ v → onto (pos 1 ℤ[ A ]· v)) d m unit divide finite f small products
