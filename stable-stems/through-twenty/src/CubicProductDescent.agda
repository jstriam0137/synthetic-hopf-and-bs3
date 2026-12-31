{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicProductDescent where

-- A ternary detector on a model of the fibre descends
-- whenever it vanishes on the suspended products from the bottom boundary.
-- Separate the 3-power in the exponent from the complementary factor.
open import Cubical.Data.Nat using (ℕ; _+_; _·_)
open import RelativeMultiple using (Divisible; Killed)
import TorsionLifts
open import MultipleLift using (Divides)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Inverse; module Torsion)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)

open import StemThree.TwoPrimaryReadout using (multiply)

import EtaAdjointBoundary
import StemSeven.EtaPre as P
open IsGroupHom
open S using (∣_∣₂)

module Degree (k n : ℕ) {J Y : Pointed₀}
  (h : Y →∙ Ω (S₊∙ (4 + k))) (j : J →∙ π'LES.fib h) where
  module F = π'LES h
  module L = EtaAdjointBoundary.On h
  B = π'Gr (1 + k) F.fib
  module G = GroupStr (snd B)
  J₂ = π'Gr (3 + n) J
  K = π'Gr (2 + n) (S₊∙ (1 + k))
  Z₀ = S₊∙ (3 + n) →∙ S₊∙ (1 + k)
  E = compGroupHom (suspMapπ'Hom {A = S₊∙ (1 + k)} (2 + n)) (compGroupHom
    (suspMapπ'Hom {A = S₊∙ (2 + k)} (3 + n)) (suspMapπ'Hom {A = S₊∙ (3 + k)} (4 + n)))
  identity : π' (4 + k) (S₊∙ (4 + k))
  identity = ∣ idfun∙ _ ∣₂

  module By (square : Divides 3 (π'∘∙Hom (3 + n) j)) (onto : isSurjective E)
    (d m : ℕ) (unit : Inverse 3 d)
    (adjust : (x : fst B) → T.∥ Σ[ u ∈ π' (2 + k) J ] Σ[ v ∈ fst B ]
      fst (π'∘∙Hom (1 + k) j) u ≡ (x G.· G.inv (pos m ℤ[ B ]· v)) ∥₁)
    (finite : Killed (d · m) K) {Z : Group₀} (f : GroupHom J₂ Z)
    (small : (x : fst J₂) → pos 3 ℤ[ Z ]· fst f x ≡ GroupStr.1g (snd Z))
    (products : (z : Z₀) (u : π' (2 + k) J) → isInKer f (fst (P.With.At.by z J) u)) where
    module C = GroupStr (snd Z)
    module D = GroupStr (snd J₂)
    b = π'∘∙Hom (3 + n) j
    H = π'Gr (3 + n) F.fib
    module X = GroupStr (snd H)
    c = fst (L.δ (1 + k)) identity

    abstract
      agree : (x y : fst J₂) → fst b x ≡ fst b y → isInKer f y → isInKer f x
      agree x y p k = sym (C.·IdR _) ∙ cong (fst f x C.·_)
        (sym (presinv (snd f) y ∙ cong C.inv k ∙ GroupTheory.inv1g Z))
        ∙ sym (pres· (snd f) x (D.inv y))
        ∙ T.rec (C.is-set _ _) (λ { (v , r) → sym (cong (fst f) r)
          ∙ homPresℤ· f v (pos 3) ∙ small v })
          (TorsionLifts.kernel b 3 square (x D.· D.inv y) (pres· (snd b) x (D.inv y)
            ∙ cong₂ X._·_ p (presinv (snd b) y) ∙ X.·InvR _))

      raised : (z : Z₀) → fst (L.δ (3 + n)) (fst E ∣ z ∣₂) ≡ fst (P.With.At.by z F.fib) c
      raised z = cong (fst (L.δ (3 + n))) (cong ∣_∣₂ (sym (∘∙-idʳ _))) ∙ L.natural z identity

      hit : (z : Z₀) (v : fst B) →
        pos (d · m) ℤ[ H ]· fst (P.With.At.by z F.fib) v ≡ 1π' (4 + n)
      hit z = S.elim (λ _ → S.isSetPathImplicit) λ u →
        let g = π'∘∙Hom (3 + n) u
            suspension = suspMapπ'Hom {A = S₊∙ (1 + k)} (2 + n)
        in sym (homPresℤ· g (fst suspension ∣ z ∣₂) (pos (d · m)))
          ∙ cong (fst g) (sym (homPresℤ· suspension ∣ z ∣₂ (pos (d · m)))
            ∙ cong (fst suspension) (finite ∣ z ∣₂) ∙ pres1 (snd suspension))
          ∙ pres1 (snd g)

    module Test (z : Z₀) where
      l = P.With.At.by z J
      r = P.With.At.by z F.fib
      module R = GroupStr (snd B)
      abstract
        discard : (v : fst B) →
          pos d ℤ[ H ]· fst r (c R.· R.inv (pos m ℤ[ B ]· v)) ≡ pos d ℤ[ H ]· fst r c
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
          ∙ rUnitℤ· Z (pos (fst unit)) }) (adjust c)

    abstract
      descend : (x : fst J₂) → isInKer (F.fib→A (3 + n)) (fst b x) → isInKer f x
      descend x k = T.rec (C.is-set _ _) (λ { (v , p) →
        T.rec (C.is-set _ _) (λ { (z , u) → all z (cong (fst (L.δ (3 + n))) u ∙ p) }) (onto v) })
        (L.exact (3 + n) (fst b x) k)
        where
        all : (z : fst K) → fst (L.δ (3 + n)) (fst E z) ≡ fst b x → isInKer f x
        all = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → C.is-set _ _)) λ z → Test.test z x

-- In the bottom degree, surjectivity of the boundary lets us absorb
-- an arbitrary multiple into the correction.
module Cokernel {J F : Pointed₀} (j : J →∙ F) (k : ℕ) where
  module Q = π'LES j
  H = π'Gr (1 + k) F
  module G = GroupStr (snd H)
  d = Q.B→fib k
  D = π'Gr k Q.fib
  module K = GroupStr (snd D)

  abstract
    adjust : isSurjective d → (m : ℕ) → Divisible m D → (x : fst H) →
      T.∥ Σ[ u ∈ π' (2 + k) J ] Σ[ v ∈ fst H ]
        fst (Q.A→B (1 + k)) u ≡ (x G.· G.inv (pos m ℤ[ H ]· v)) ∥₁
    adjust onto m divide x = T.rec T.squash₁ (λ { (z , p) → T.rec T.squash₁
      (λ { (v , q) → T.map (λ { (u , r) → u , v , r })
        (Q.Ker-B→fib⊂Im-A→B k (x G.· G.inv (pos m ℤ[ H ]· v)) (kill v (cong (pos m ℤ[ D ]·_) q ∙ p))) })
        (onto z) }) (divide (fst d x))
      where
      kill : (v : fst H) → pos m ℤ[ D ]· fst d v ≡ fst d x →
        isInKer d (x G.· G.inv (pos m ℤ[ H ]· v))
      kill v p = pres· (snd d) x _ ∙ cong (fst d x K.·_) (presinv (snd d) _
        ∙ cong K.inv (homPresℤ· d v (pos m) ∙ p)) ∙ K.·InvR _
