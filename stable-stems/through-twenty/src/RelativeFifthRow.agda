{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module RelativeFifthRow where

-- The linear functional governing the ambiguity of an observation
-- of degree 63, written on the four lower coordinates it uses.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; module Connecting)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
open IsGroupHom using (pres·)

H : Pointed₀ → ℕ → AbGroup ℓ-zero
H X n = coHomRedGr n ℤ/2 X

module On (X : Pointed₀) where
  private module A = AbGroupStr (snd (H X 63))
  private module B = AbGroupStr (snd (H X 64))
  record Tracks : Type where
    constructor tracks
    field
      at₀ : fst (H X 45)
      at₂ : fst (H X 54)
      at₃ : fst (H X 59)
      at₅ : fst (H X 62)

  record Values : Type where
    constructor values
    field
      at₀ : fst (H X 46)
      at₂ : fst (H X 55)
      at₃ : fst (H X 60)
      at₅ : fst (H X 63)

  read : Tracks → fst (H X 63)
  read (tracks a b c d) = SqRed⁺ 62 1 d A.+ (SqRed⁺ 59 4 c A.+
    (SqRed⁺ 57 6 (SqRed⁺ 55 2 (SqRed⁺ 54 1 b)) A.+ (SqRed⁺ 55 8 (SqRed⁺ 54 1 b) A.+
    (SqRed⁺ 51 12 (SqRed⁺ 45 6 a) A.+ SqRed⁺ 48 15 (SqRed⁺ 45 3 a)))))

  upper : Values → fst (H X 64)
  upper (values a b c d) = SqRed⁺ 63 1 d B.+ (SqRed⁺ 60 4 c B.+
    (SqRed⁺ 58 6 (SqRed⁺ 56 2 (SqRed⁺ 55 1 b)) B.+ (SqRed⁺ 56 8 (SqRed⁺ 55 1 b) B.+
    (SqRed⁺ 52 12 (SqRed⁺ 46 6 a) B.+ SqRed⁺ 49 15 (SqRed⁺ 46 3 a)))))

  plus : Values → Values → Values
  plus (values a b c d) (values e f g h) = values
    (AbGroupStr._+_ (snd (H X 46)) a e) (AbGroupStr._+_ (snd (H X 55)) b f)
    (AbGroupStr._+_ (snd (H X 60)) c g) (AbGroupStr._+_ (snd (H X 63)) d h)

  private
    module V (n : ℕ) = AbGroupStr (snd (H X n))
    sq : (n i : ℕ) (a b : fst (H X n)) {d : fst (H X n)} → d ≡ V._+_ n a b →
      SqRed⁺ n i d ≡ V._+_ (n + i) (SqRed⁺ n i a) (SqRed⁺ n i b)
    sq n i a b e = cong (SqRed⁺ n i) e ∙ pres· (snd (SqRed⁺Hom {A = X} n i)) a b

    ⊕ : {a b c d e f : fst (H X 64)} → e ≡ a B.+ b → f ≡ c B.+ d →
      e B.+ f ≡ (a B.+ c) B.+ (b B.+ d)
    ⊕ {a} {b} {c} {d} p q = cong₂ B._+_ p q ∙ B.+Assoc _ _ _
      ∙ cong (B._+ d) (sym (B.+Assoc _ _ _) ∙ cong (a B.+_) (B.+Comm b c) ∙ B.+Assoc _ _ _)
      ∙ sym (B.+Assoc _ _ _)

  abstract
    linear : (x y : Values) → upper (plus x y) ≡ upper x B.+ upper y
    linear (values a b c d) (values e f g h) =
      ⊕ (sq 63 1 d h refl) (⊕ (sq 60 4 c g refl)
        (⊕ (sq 58 6 (SqRed⁺ 56 2 (SqRed⁺ 55 1 b)) (SqRed⁺ 56 2 (SqRed⁺ 55 1 f))
          (sq 56 2 (SqRed⁺ 55 1 b) (SqRed⁺ 55 1 f) (sq 55 1 b f refl)))
        (⊕ (sq 56 8 (SqRed⁺ 55 1 b) (SqRed⁺ 55 1 f) (sq 55 1 b f refl))
        (⊕ (sq 52 12 (SqRed⁺ 46 6 a) (SqRed⁺ 46 6 e) (sq 46 6 a e refl))
           (sq 49 15 (SqRed⁺ 46 3 a) (SqRed⁺ 46 3 e) (sq 46 3 a e refl))))))

module Along {A Y : Pointed₀} (p : A →∙ Y) where
  C = PointedArrow.Cofiber p
  module D (n : ℕ) = LES.Sequence p ℤ/2 n
  module T = On A
  module V = On C

  up : T.Tracks → V.Values
  up (T.tracks a b c d) = V.values (fst (D.connecting 45) a) (fst (D.connecting 54) b)
    (fst (D.connecting 59) c) (fst (D.connecting 62) d)
  private
    module B = AbGroupStr (snd (H C 64))
    module F = AbGroupStr (snd (H A 63))
    sq : (n i : ℕ) (a : fst (H A n)) {b : fst (H C (suc n))} → b ≡ fst (D.connecting n) a →
      SqRed⁺ (suc n) i b ≡ fst (D.connecting (n + i)) (SqRed⁺ n i a)
    sq n i a q = cong (SqRed⁺ (suc n) i) q ∙ Connecting.Sq-connecting p n i a

    ⊕ : {a b : fst (H C 64)} {c d : fst (H A 63)} →
      a ≡ fst (D.connecting 63) c → b ≡ fst (D.connecting 63) d →
      a B.+ b ≡ fst (D.connecting 63) (c F.+ d)
    ⊕ {c = c} {d} e f = cong₂ B._+_ e f ∙ sym (pres· (snd (D.connecting 63)) c d)

  abstract
    connects : (t : T.Tracks) → V.upper (up t) ≡ fst (D.connecting 63) (T.read t)
    connects (T.tracks a b c d) = ⊕ (sq 62 1 d refl) (⊕ (sq 59 4 c refl)
      (⊕ (sq 57 6 (SqRed⁺ 55 2 (SqRed⁺ 54 1 b)) (sq 55 2 (SqRed⁺ 54 1 b) (sq 54 1 b refl)))
      (⊕ (sq 55 8 (SqRed⁺ 54 1 b) (sq 54 1 b refl))
      (⊕ (sq 51 12 (SqRed⁺ 45 6 a) (sq 45 6 a refl))
         (sq 48 15 (SqRed⁺ 45 3 a) (sq 45 3 a refl))))))
