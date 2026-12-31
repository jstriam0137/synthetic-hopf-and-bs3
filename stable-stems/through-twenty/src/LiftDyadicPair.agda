{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LiftDyadicPair where

-- A pair of elements with the right periods lifts the entire
-- two-generator quotient if its terminal involutions are independent.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import CyclicStabilization using (combine)
open import CyclicDyadicPair using (Independent; module Pair)
open import DyadicPowers using (dyadic; natural; size)
open import ThreeByThree using (send; Period)
open IsGroupHom

module Along (r s m n : ℕ) (a : size (suc r) ≡ 2 + m) (b : size (suc s) ≡ 2 + n)
  {H G : Group₀} (c : Comm H) (d : Comm G) (p : GroupHom H G)
  (small : Bound ((2 + m) · (2 + n)) (fst G))
  (x y : fst H) (t : dyadic H (suc r) x ≡ GroupStr.1g (snd H))
  (u : dyadic H (suc s) y ≡ GroupStr.1g (snd H))
  (ind : Independent G r s (fst p x) (fst p y)) where
  private
    module V = GroupStr (snd G)
    module M = Pair r s m n a b
    module Z = M.With G d (fst p x) (fst p y) ind
    module P = M.A.Into {H} x t
    module Q = M.B.Into {H} y u
    f = combine c P.f Q.f
    e = Z.chart small
    back = invEq (fst e)
    abstract
      square : (z : fst M.C) → fst p (fst f z) ≡ fst Z.f z
      square (i , j) = pres· (snd p) (fst P.f i) (fst Q.f j)
        ∙ cong₂ V._·_ (homPresℤ· p x (pos (fst i))) (homPresℤ· p y (pos (fst j)))

  section : GroupHom G H
  section = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) f

  abstract
    right : (v : fst G) → fst p (fst section v) ≡ v
    right v = square (back v) ∙ secEq (fst e) v

    primary : (v : fst G) → dyadic H (suc r + suc s) (fst section v) ≡ GroupStr.1g (snd H)
    primary v = sym (natural f (suc r + suc s) (back v))
      ∙ cong (fst f) (M.period (back v)) ∙ pres1 (snd f)

-- If ab is −1 modulo e, b times an a-multiple maps to the
-- negative of the original class in an exponent-e quotient.
module Negative {H G : Group₀} (c : Comm H) (p : GroupHom H G)
    (e a b k : ℕ) (eq : suc (b · a) ≡ k · e) where
  by = Torsion.scale H c b
  value : fst H → fst H
  value x = fst by (pos a ℤ[ H ]· x)

  abstract
    killed : (x : fst H) → Period e H (pos a ℤ[ H ]· x) → Period e H (value x)
    killed x t = send {n = e} by _ t

    negative : (x : fst H) → Period e G (fst p x) → fst p (value x) ≡ GroupStr.inv (snd G) (fst p x)
    negative x t = cong (fst p) (sym (multiply H x b a)) ∙ homPresℤ· p x (pos (b · a))
      ∙ GroupTheory.invUniqueR G {g = fst p x} {h = pos (b · a) ℤ[ G ]· fst p x}
        (cong (λ i → pos i ℤ[ G ]· fst p x) eq ∙ multiply G (fst p x) k e
          ∙ cong (pos k ℤ[ G ]·_) t ∙ rUnitℤ· G _)
