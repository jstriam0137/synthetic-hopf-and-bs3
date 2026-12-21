{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimDirection where

-- The only possible odd obstruction to coming from the bottom
-- sphere is carried by a single cross term S¹⁶ → S⁷ ∨ S¹⁰.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π'; π'Iso)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.JamesReading using (module M)
import TwelfthBottom
import TwelfthFourthTest
import RimColumns
import JamesPair
import CrossAttachment as C
import CrossBound
open IsGroupHom

F = π'Gr 15 M.Q.fib
J₂ = π'Gr 16 M.stage
i = M.Q.A→B 16
δ = M.Q.B→fib 15
module U = GroupStr (snd J₂)
module V = GroupStr (snd F)

scale : fst J₂ → fst J₂
scale x = pos 8 ℤ[ J₂ ]· (pos 2 ℤ[ J₂ ]· (pos 16 ℤ[ J₂ ]· x))

Spans : fst J₂ → Type₀
Spans c = (x : fst J₂) → T.∥ Σ[ k ∈ ℤ ] isInIm i
  (scale x U.· U.inv (k ℤ[ J₂ ]· c)) ∥₁

module Relative where
  module Pair = JamesPair.At M.rim M.rim-connected
  p = M.Q.fib→A 15
  projection : M.Q.fib →∙ S₊∙ 4
  projection = fst , refl
  sphere : S₊∙ 16 ≃∙ C.Top
  sphere = isoToEquiv (invIso (IsoSphereJoin 6 9)) , refl
  e = π'Iso 15 sphere
  cross = compGroupHom (GroupEquiv→GroupHom e) C.a
  root = S.∣ idfun∙ (S₊∙ 16) ∣₂
  z = fst cross root

  abstract
    cyclic : (x : fst C.V) → T.∥ Σ[ k ∈ ℤ ] k ℤ[ C.V ]· z ≡ pos 2 ℤ[ C.V ]· x ∥₁
    cyclic x = T.map (λ { (v , t) →
      let u = invEq (fst e) v
          m = πₙ'Sⁿ-gen-by-idfun 15 u
      in fst m , sym (homPresℤ· cross root (fst m)) ∙ cong (fst cross) (sym (snd m))
        ∙ cong (fst C.a) (secEq (fst e) v) ∙ t })
      (C.double TwelfthFourthTest.Values.binary x)

    triangle : (h : JamesPair.W →∙ M.Q.fib) (v : fst C.V) →
      fst p (fst (π'∘∙Hom 15 h) v) ≡ fst (π'∘∙Hom 15 (projection ∘∙ h)) v
    triangle h = S.elim (λ _ → S.isSetPathImplicit) λ u →
      cong S.∣_∣₂ (sym (∘∙-assoc projection h u))

  module At (h : JamesPair.W →∙ M.Q.fib)
      (covers : (x : fst F) → isInIm (π'∘∙Hom 15 h) (pos 16 ℤ[ F ]· x)) where
    a = π'∘∙Hom 15 h
    y = fst a z
    abstract
      hit : isInIm δ (pos 8 ℤ[ F ]· y)
      hit = M.Q.Ker-fib→A⊂Im-B→fib 15 _
        (homPresℤ· p y (pos 8) ∙ cong (pos 8 ℤ[ π'Gr 15 (S₊∙ 4) ]·_) (triangle h z)
          ∙ CrossBound.eight (projection ∘∙ h) z)

      line : (v : fst F) →
        T.∥ Σ[ k ∈ ℤ ] k ℤ[ F ]· y ≡ pos 2 ℤ[ F ]· (pos 16 ℤ[ F ]· v) ∥₁
      line v = T.rec T.squash₁ (λ { (b , t) → T.map (λ { (k , s) →
        k , sym (homPresℤ· a z k) ∙ cong (fst a) s ∙ homPresℤ· a b (pos 2)
          ∙ cong (pos 2 ℤ[ F ]·_) t }) (cyclic b) }) (covers v)

      spans : (c : fst J₂) → fst δ c ≡ pos 8 ℤ[ F ]· y → Spans c
      spans c t x = T.map (λ { (k , u) → k ,
        M.Q.Ker-B→fib⊂Im-A→B 15 _
          (pres· (snd δ) (scale x) (U.inv (k ℤ[ J₂ ]· c))
            ∙ cong₂ V._·_ (read x)
              (presinv (snd δ) (k ℤ[ J₂ ]· c)
                ∙ cong V.inv (homPresℤ· δ c k ∙ cong (k ℤ[ F ]·_) t
                  ∙ sym (homPresℤ· scale₈ y k) ∙ cong (pos 8 ℤ[ F ]·_) u))
            ∙ V.·InvR _) }) (line (fst δ x))
        where
        open import StemSeven.TorsionTransfer using (module Torsion)
        open import Cubical.Homotopy.Group.Base using (π'-comm)
        scale₈ : Cubical.Algebra.Group.Morphisms.GroupHom F F
        scale₈ = Torsion.scale F (π'-comm 14 {A = M.Q.fib}) 8
        read : (u : fst J₂) → fst δ (scale u) ≡
          pos 8 ℤ[ F ]· (pos 2 ℤ[ F ]· (pos 16 ℤ[ F ]· fst δ u))
        read u = homPresℤ· δ (pos 2 ℤ[ J₂ ]· (pos 16 ℤ[ J₂ ]· u)) (pos 8)
          ∙ cong (pos 8 ℤ[ F ]·_) (homPresℤ· δ (pos 16 ℤ[ J₂ ]· u) (pos 2)
            ∙ cong (pos 2 ℤ[ F ]·_) (homPresℤ· δ u (pos 16)))

open Relative

abstract
  direction : T.∥ Σ[ c ∈ fst J₂ ] Spans c ∥₁
  direction = T.rec T.squash₁ (λ { (g , sur) → T.rec T.squash₁ (λ { (h , cover) →
    T.map (λ { (c , t) → c , At.spans h cover c t }) (At.hit h cover) })
      (Pair.cover 16 RimColumns.mono g sur TwelfthBottom.cofiber) }) RimColumns.generator
