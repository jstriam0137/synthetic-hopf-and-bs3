{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimCrossCover where

-- A class of infinite order killed by the attachment supplies an
-- infinite direction for the cofiber boundary. A cyclic readout of
-- the cofiber then bounds the image of the inclusion in degree 17.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Int using (ℤ; pos)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfKernel.AttachmentKernel using (post-injective)
open import HopfInvariantOne.Geometry.CofiberCogapConnectivity using (module Cogap)
import FibreConeExcision as Ex
import RimCrossKernel
open IsGroupHom

module At {W F : Pointed₀} (h : W →∙ F) (cW : isConnected 8 (typ W))
    (ch : isConnectedFun 13 (fst h)) (z : π' 16 W)
    (infinite : (n : ℕ) → pos (suc n) ℤ[ π'Gr 15 W ]· z ≡ 1π' 16 → ⊥)
    (killed : isInKer (π'∘∙Hom 15 h) (pos 24 ℤ[ π'Gr 15 W ]· z)) where
  module B = Cogap h
  module L = π'LES B.quotient
  module E = Ex.Attachment 16 7 11 refl cW h (isConnectedFunSubtr 12 1 _ ch)

  H = π'Gr 15 L.fib
  C = P.cofib∙ (fst h)
  A = π'Gr 16 C
  p = L.B→fib 15
  q = L.fib→A 15
  g = π'∘∙Hom 15 B.cogap
  Z = fst g z

  abstract
    lift-infinite : (n : ℕ) → pos (suc n) ℤ[ H ]· Z ≡ 1π' 16 → ⊥
    lift-infinite n t = infinite n (post-injective 15 B.cogap
      (isConnectedFunSubtr 18 1 _ (B.Connectivity.cogap-connected 7 12 cW ch)) _
      (homPresℤ· g z (pos (suc n)) ∙ t))

    agrees : (x : π' 16 W) → fst q (fst g x) ≡ fst (π'∘∙Hom 15 h) x
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
      (sym (∘∙-assoc (fst , refl) B.cogap u)
        ∙ cong (_∘∙ u) (ΣPathP (refl , sym (rUnit (snd h)))))

    hit : isInIm p (pos 24 ℤ[ H ]· Z)
    hit = L.Ker-fib→A⊂Im-B→fib 15 _
      (cong (fst q) (sym (homPresℤ· g z (pos 24))) ∙ agrees _ ∙ killed)

  module With (D : Group₀) (d : GroupHom A D)
      (kernel : (x : fst A) → isInKer d x → pos 2 ℤ[ A ]· x ≡ 1π' 17)
      (a : fst D) (line : (x : fst A) → T.∥ Σ[ k ∈ ℤ ] pos 4 ℤ[ D ]· fst d x ≡ k ℤ[ D ]· a ∥₁) where
    module K = RimCrossKernel.At p d Z lift-infinite hit kernel a line
    abstract
      cover : (y : π' 17 F) → isInIm (π'∘∙Hom 16 h) (pos 8 ℤ[ π'Gr 16 F ]· y)
      cover y = E.kernel _ (homPresℤ· (L.A→B 16) y (pos 8)
        ∙ K.eight _ (L.Im-A→B⊂Ker-B→fib 15 _ T.∣ y , refl ∣₁))
