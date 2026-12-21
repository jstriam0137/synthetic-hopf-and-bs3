{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FreeLoopTest where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (fiber; invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lCancel; lUnit; rUnit; rCancel; assoc)
open import Cubical.Data.Unit using (tt; Unit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos; abs; ℤ)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; suspFun)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙; ΩfunExtIso)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; IsoΩSphereMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import CellObstruction using (Null; free; pointed; attach)
import LoopSquare
open ST using (∣_∣₂)

-- Free nullity after suspension tests maps to arbitrary loop
-- components. No choice of a path to the neutral component is needed.
open import Cubical.Homotopy.Loopspace using (Ω^_)
open import StemSeven.JamesJoin using (up)

private
  module Single {X Z : Type₀} {Y : Pointed₀} (x : X) (f : X → Z)
      (g : Z → typ (Ω Y)) where
    h : Susp Z → typ Y
    h north = pt Y
    h south = pt Y
    h (merid z i) = g z i

    test : (a : Susp X → typ Y) → Type₀
    test a = (z : X) → cong a (merid z) ≡ cong a (merid x)

    abstract
      down : Null (h ∘ suspFun f) → Null (g ∘ f)
      down = T.map λ { (c , p) → g (f x) , funExt
        (subst test (sym p) (λ _ → refl)) }

RaisedNull : {X Z : Type₀} (n : ℕ) (f : X → Z) → Type₀
RaisedNull 0 f = Null f
RaisedNull (suc n) f = RaisedNull n (suspFun f)

abstract
  loops : {X Z : Type₀} {Y : Pointed₀} (n : ℕ) (x : X) (f : X → Z)
    (g : Z → typ ((Ω^ n) Y)) → RaisedNull n f → Null (g ∘ f)
  loops 0 x f g = T.map λ { (c , p) → g c , cong (g ∘_) p }
  loops {Y = Y} (suc n) x f g p = Single.down {Y = (Ω^ n) Y} x f g
    (loops {Y = Y} n north (suspFun f) (Single.h {Y = (Ω^ n) Y} x f g) p)

  maps : {X Z : Type₀} {Y : Pointed₀} (n : ℕ) (x : X) (f : X → Z)
    (g : Z → (S₊∙ n →∙ Y)) → RaisedNull n f → Null (g ∘ f)
  maps {Y = Y} n x f g p = let e = IsoΩSphereMap {A = Y} n in
    T.map (λ { (c , q) → Iso.fun e c , funExt λ z → sym (Iso.sec e (g (f z)))
      ∙ cong (Iso.fun e) (funExt⁻ q z) })
      (loops {Y = Y} n x f (Iso.inv e ∘ g) p)
