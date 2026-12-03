{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.TaggedReducedOperationWords where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_; +-comm; module PlusBis)
open PlusBis using (+'≡+)
open import Cubical.Data.List.Base using (_∷_; [])
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomRed)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import HopfInvariantOne.Geometry.SteenrodExpressionEvaluation using (module DegreeTransport)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
open import HopfInvariantOne.Geometry.IteratedTopSquare using (forget)
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as R
import HopfInvariantOne.Geometry.StableReducedWordInclusion as L
import HopfInvariantOne.SteenrodSource.AdmissibleEvaluation as W
import HopfInvariantOne.Algebra.AdmissibleWords as A
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)

module At (n : ℕ) where
  K = EM∙ ℤ/2 n
  module U = W.Universal n using (Space; fundamental; generator; module C)
  module C = U.C using (Class; inclusion; apply-square; word-degree; module T)
  private
    module M = R.At K using (embed; square)
    module B = L.At K using (module Data)
    fund = ST.∣ idfun∙ K ∣₂
    reflect : (x y : C.Class) → x .fst ≡ y .fst → C.inclusion x ≡ C.inclusion y → x ≡ y
    reflect (a , x) (b , y) p = J (λ b p → (v : coHom b ℤ/2 U.Space) → C.inclusion (a , x) ≡ C.inclusion (b , v) → (a , x) ≡ (b , v))
      (λ v e → cong (a ,_) (C.T.ι-injective a e)) p y
  tag : (l : ℕ) → coHomRed l ℤ/2 K → C.Class
  tag l x = l , forget K l x
  transported : {l t : ℕ} (p : l ≡ t) (x : coHomRed l ℤ/2 K) → tag t (reduced-degree-map p x) ≡ tag l x
  transported {l} = J (λ t p → (x : coHomRed l ℤ/2 K) → tag t (reduced-degree-map p x) ≡ tag l x)
    (λ x → cong (tag l) (DegreeTransport.degree-refl x))
  square : (l i : ℕ) (x : coHomRed l ℤ/2 K) → tag (l + i) (SqRed⁺ l i x) ≡ C.apply-square i (tag l x)
  square l i x = reflect _ _ (sym (+'≡+ i l ∙ +-comm i l)) (M.square l i x ∙ C.T.Sq-inclusion l i (forget K l x))
  word : (d : ℕ) (w : BasisWord d) → tag (n + d) (B.Data.word n (w .fst) fund d (w .snd .snd)) ≡ U.generator (w .fst)
  word d w = reflect _ _ (sym (C.word-degree (w .fst) (n , U.fundamental) ∙ cong (n +_) (w .snd .snd)))
    (B.Data.actual n (w .fst) fund d (w .snd .snd))
  composite : (d i : ℕ) (w : BasisWord d) {t : ℕ} (p : (n + d) + i ≡ t) →
    tag t (reduced-degree-map p (SqRed⁺ (n + d) i (B.Data.word n (w .fst) fund d (w .snd .snd)))) ≡ U.generator (i ∷ w .fst)
  composite d i w p = transported p _ ∙ square (n + d) i _ ∙ cong (C.apply-square i) (word d w)
  single : (i : ℕ) → tag (n + i) (SqRed⁺ n i fund) ≡ U.generator (i ∷ [])
  single i = square n i fund
