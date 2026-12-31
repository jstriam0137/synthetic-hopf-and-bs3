{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenMooreExponent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.CircleExponents using (Exponent)
open IsGroupHom

-- An incidence of absolute value d kills both the image of
-- the bottom cell and the kernel on the preceding sphere.
open import CellObstruction using (pointed; Degree; module Arithmetic)
import StemSeven.MooreCone as Cone
import MooreIncidence as M

module At (l m : ℕ) (u : S₊ (suc m) → S₊ (suc m))
  (r : suc (suc l) + 1 ≤ (suc (suc m) + suc m)) where
  open import Cubical.HITs.Susp using (suspFun)
  private module P₀ = M.Pair m u
  module L = P₀.At (suc l) r
  open P₀ using (A; g)
  module O = Cone.On (suc m) (suspFun u)
  open L public using (G; H; b; bound)
  module Q = O.Q
  module Z = GroupStr (snd G)
  module V = GroupStr (snd H)

  module DegreeMap (c : 1 ≤ ((m + suc m) ∸ suc l)) (c' : 1 ≤ ((m + suc m) ∸ l))
      (d : ℕ) (p : Degree (suc m) g d) where
    private
      post = π'∘∙Hom (suc (suc l)) g
      abstract
        zero : (x : π' (suc (suc (suc l))) A) → fst b (fst post x) ≡ 1π' (suc (suc (suc l)))
        zero = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
          pointed (O.bottom ∘∙ (g ∘∙ v)) T.∣ P.inl tt , funExt (λ z → sym (P.push (fst v z))) ∣₁

    abstract
      low : (v : π' (suc (suc (suc l))) A) → pos d ℤ[ G ]· fst b v ≡ Z.1g
      low v = cong (λ j → pos j ℤ[ G ]· fst b v) (sym (fst (snd p)))
        ∙ Arithmetic.positive G (fst b v) (fst p) (sym (homPresℤ· b v (fst p))
          ∙ cong (fst b) (sym (M.Action.scale m (suc l) c g p v)) ∙ zero v)

      high : (v : fst H) → isInKer L.r v → pos d ℤ[ H ]· v ≡ V.1g
      high v z = cong (λ j → pos j ℤ[ H ]· v) (sym (fst (snd p)))
        ∙ Arithmetic.positive H v (fst p) (sym (M.Action.scale m l c' g p v) ∙ z)
