{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleInversionAt where

-- For evaluation followed by any map, the contribution of the
-- twelve-cell modulo the ten-skeleton has exponent two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (suspFun)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SevenIncidence using (Long)
open import EightIncidence using (Model)
open import StemSeven.EnhancedChain using (Enhanced)
open import StemSeven.NineRunExcision using (up)
open import CircleInversionKernel using (S; module TwoCells)
open import CircleInversionSign using (eval)
import CircleInversionSign as Sign
import CircleInversionLift
open IsGroupHom

module On (s : Model) (c : isConnected 4 (P.cofib (Enhanced.a₉ (Long.e (Model.earlier s)))))
    (cx : isConnected 4 (CircleInversionLift.On.X s)) {C : Pointed₀} (post : S₊∙ 15 →∙ C) where
  open Model s using (earlier)
  open Long earlier using (e; a₁₁)
  open Enhanced e using (a₉; a₁₀)
  open CircleInversionLift.On s using (g; X; flip; dim₁₁)
  module B = TwoCells c a₁₀ a₁₁ dim₁₁
  f : S X →∙ S₊∙ 15
  f = up 12 (eval ∘ suspFun g) , refl
  sent = π'∘∙Hom 27 (post ∘∙ f)
  G = π'Gr 27 B.Y
  D = π'Gr 27 C

  private
    module V = GroupStr (snd G)
    module U = GroupStr (snd D)
    abstract
      opposite : (h : X → X) → g ∘ h ≡ sym ∘ g → (x : fst G) →
        fst sent (fst (π'∘∙Hom 27 (B.H h)) x) ≡ U.inv (fst sent x)
      opposite h p x = agree _ ∙ cong (fst (π'∘∙Hom 27 post)) (Sign.On.opposite g h p x)
        ∙ presinv (snd (π'∘∙Hom 27 post)) _ ∙ cong U.inv (sym (agree x))
        where
        agree : (x : fst G) → fst sent x ≡ fst (π'∘∙Hom 27 post) (fst (π'∘∙Hom 27 f) x)
        agree = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂ (∘∙-assoc post f u)

  Low : ℕ → Type₀
  Low d = (f : S (P.cofib a₉) →∙ C) (x : π' 28 (S (P.cofib a₉))) →
    isInKer (π'∘∙Hom 27 f) (pos d ℤ[ π'Gr 27 (S (P.cofib a₉)) ]· x)

  abstract
    two : (d : ℕ) → Low d → (x : fst G) → isInKer sent (pos (d · 2) ℤ[ G ]· x)
    two d low x = T.rec (ST.squash₂ _ _) (λ { (h , p , q) →
      T.rec (ST.squash₂ _ _) (λ { (u , e) →
      T.rec (ST.squash₂ _ _) (λ { (v , t) →
        cong (fst sent) (multiply G x d 2) ∙ homPresℤ· sent _ (pos d)
        ∙ cong (pos d ℤ[ D ]·_) (homPresℤ· sent x (pos 2) ∙ cong (fst sent x U.·_)
           (U.·IdR _ ∙ sym (GroupTheory.invInv D _) ∙ cong U.inv (sym (opposite h p x))
           ∙ sym (presinv (snd sent) _)) ∙ sym (pres· (snd sent) _ _)
           ∙ cong (fst sent) (sym e ∙ cong (fst (π'∘∙Hom 27 B.j)) (sym t)))
        ∙ sym (homPresℤ· sent _ (pos d))
        ∙ cong (fst sent) (sym (homPresℤ· (π'∘∙Hom 27 B.j) _ (pos d))
           ∙ cong (fst (π'∘∙Hom 27 B.j)) (sym (homPresℤ· (π'∘∙Hom 27 B.i) v (pos d))))
        ∙ final _ ∙ low (((post ∘∙ f) ∘∙ B.j) ∘∙ B.i) v }) (B.earlier u) }) (B.difference h q x) })
      (flip cx)
      where
      final : (v : π' 28 (S (P.cofib a₉))) →
        fst sent (fst (π'∘∙Hom 27 B.j) (fst (π'∘∙Hom 27 B.i) v)) ≡
          fst (π'∘∙Hom 27 (((post ∘∙ f) ∘∙ B.j) ∘∙ B.i)) v
      final = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
        (sym (∘∙-assoc (post ∘∙ f) B.j (B.i ∘∙ u)) ∙ sym (∘∙-assoc ((post ∘∙ f) ∘∙ B.j) B.i u))
