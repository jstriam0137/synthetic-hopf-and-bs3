{-# OPTIONS --safe --cubical --guardedness #-}
module LoopProductClient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; true; false; not; notEquiv)
open import Cubical.HITs.S1 using (S¹)
open import Cubical.HITs.RPn.Base using (Bool*)
import LowerProjectiveTowers as T
import LowerCayleyDickson as D
import LowerLineComparisons as L
import RankOne.CircleDelooping as C
import StandardProjectiveClient as Standard

private
  read = T.real-loops .fst .fst
  mark : Bool → Bool* ≡ Bool*
  mark true = refl
  mark false = L.swap
  code : (s : Bool) → read (mark s) ≡ s
  code true = T.real-loops .snd
  code false = cong not (uaβ notEquiv false)
  recover : (p : Bool* ≡ Bool*) → mark (read p) ≡ p
  recover p = sym (retEq (T.real-loops .fst) (mark (read p)))
    ∙ cong (invEq (T.real-loops .fst)) (code (read p)) ∙ retEq (T.real-loops .fst) p

  table : (a b : Bool) → read (mark a ∙ mark b) ≡ L.sign-translation a .fst b
  table true b = cong read (sym (lUnit (mark b))) ∙ code b
  table false true = cong read (sym (rUnit L.swap)) ∙ code false
  table false false = cong not (substComposite fst L.swap L.swap false
    ∙ cong (transport (ua notEquiv)) (uaβ notEquiv false) ∙ uaβ notEquiv true)

real-loop-product : (p q : Bool* ≡ Bool*) → read (p ∙ q) ≡ L.sign-translation (read p) .fst (read q)
real-loop-product p q = cong read (cong₂ _∙_ (sym (recover p)) (sym (recover q))) ∙ table (read p) (read q)

complex-loop-product : (x y : S¹) → C.loop-at (D.multiply x y) ≡ C.loop-at x ∙ C.loop-at y
complex-loop-product x y = cong C.loop-at (D.agrees x y) ∙ C.loop-product x y
