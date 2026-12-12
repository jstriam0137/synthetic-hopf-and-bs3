{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.WordCoordinates where

-- Integral coordinates on the loop space ΩS³. The coefficient of
-- the kth divided power is read by differentiating k times and
-- evaluating the result on the empty word.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; module PlusBis)
open import Cubical.Data.Int.Base using (pos; ℤ)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupIso; invGroupIso; GroupIso→GroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (gen₁-by; homPresℤ·; rUnitℤ·ℤ; _ℤ[_]·_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as T
import Cubical.HITs.James.Base as J
import Cubical.HITs.James.LoopSuspEquiv as JL
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (coHomPointedElim)
open import Cubical.ZCohomology.Groups.Connected using (H⁰-connected)
open import JamesThreeLetterProduct using (linear; quadratic; cubic)
open import StemSeven.JamesPowers using (W; u; quartic; quintic)
open import StemSeven.ProjectiveExtension using (L)
import StemSeven.WordDerivative as D
open PlusBis

encode : L ≃ W
encode = JL.ΩΣ≃J (S₊∙ 2) (isConnectedSubtr 2 1 (sphereConnected 2))

connected : isConnected 3 L
connected = isConnectedPath 3 (sphereConnected 3) _ _

private
  conn : isConnected 3 W
  conn = isConnectedRetract 3 (invEq encode) (fst encode) (secEq encode) connected

  paths : (w : W) → PT.∥ J.[] ≡ w ∥₁
  paths w = T.rec PT.squash₁ PT.∣_∣₁
    (fst (isConnectedPath 1 (isConnectedSubtr 2 1 conn) J.[] w))

  abstract
    first : (x : coHom 1 W) → x ≡ 0ₕ 1
    first = coHomPointedElim 0 J.[] (λ _ → ST.squash₂ _ _) λ f p →
      cong ST.∣_∣₂ (funExt λ w → cong (T.rec (T.isOfHLevelTrunc 3) f)
        (isContr→isProp conn T.∣ w ∣ₕ T.∣ J.[] ∣ₕ) ∙ p)

  shift-zero : (n : ℕ) → ((x : coHom n W) → x ≡ 0ₕ n) →
    (x : coHom (2 +' n) W) → x ≡ 0ₕ (2 +' n)
  shift-zero n step x = D.On.kernel n x (step _)

abstract
  ninth : (x : coHom 9 L) → x ≡ 0ₕ 9
  ninth x = isoFunInjective (fst (coHomIso 9 (equivToIso (invEquiv encode)))) _ _
    (shift-zero 7 (shift-zero 5 (shift-zero 3 (shift-zero 1 first))) _)

Coordinate : (n : ℕ) (a : coHom n W) → Type₀
Coordinate n a = Σ[ e ∈ GroupIso (coHomGr n W) ℤGroup ] Iso.fun (fst e) a ≡ pos 1

private
  raise : (n : ℕ) (f : W → coHomK (2 +' n)) (d : W → coHomK n) →
    D.On.Law n f d → Coordinate n ST.∣ d ∣₂ → Coordinate (2 +' n) ST.∣ f ∣₂
  raise n f d law (e , p) = compGroupIso (D.On.shift n) e ,
    (cong (Iso.fun (fst e)) (D.On.compute n f d law) ∙ p)

  abstract
    base : Coordinate 0 ST.∣ (λ _ → pos 1) ∣₂
    base = H⁰-connected J.[] paths , refl

    one : Coordinate 2 ST.∣ linear ∣₂
    one = raise 0 linear (λ _ → pos 1)
      (λ x w → cong (_+ₖ linear w) (sym (rUnitₖ 2 (u x)))) base

    two : Coordinate 4 ST.∣ quadratic ∣₂
    two = raise 2 quadratic linear (λ _ _ → refl) one

    three : Coordinate 6 ST.∣ cubic ∣₂
    three = raise 4 cubic quadratic (λ _ _ → refl) two

    four : Coordinate 8 ST.∣ quartic ∣₂
    four = raise 6 quartic cubic (λ _ _ → refl) three

    five : Coordinate 10 ST.∣ quintic ∣₂
    five = raise 8 quintic quartic (λ _ _ → refl) four

D₁ = coHomFun 2 (fst encode) ST.∣ linear ∣₂
D₄ = coHomFun 8 (fst encode) ST.∣ quartic ∣₂
D₅ = coHomFun 10 (fst encode) ST.∣ quintic ∣₂

Integral : (n : ℕ) (a : coHom n L) → Type₀
Integral n a = Σ[ e ∈ GroupIso (coHomGr n L) ℤGroup ] Iso.fun (fst e) a ≡ pos 1

private
  transfer : (n : ℕ) (a : coHom n W) → Coordinate n a →
    Integral n (coHomFun n (fst encode) a)
  transfer n a (e , p) = compGroupIso (invGroupIso pull) e ,
    (cong (Iso.fun (fst e)) (Iso.ret (fst pull) a) ∙ p)
    where
    pull = coHomIso n (equivToIso encode)

abstract
  bottom : Integral 2 D₁
  bottom = transfer 2 ST.∣ linear ∣₂ one

  eighth : Integral 8 D₄
  eighth = transfer 8 ST.∣ quartic ∣₂ four

  tenth : Integral 10 D₅
  tenth = transfer 10 ST.∣ quintic ∣₂ five

  generated : (n : ℕ) (a : coHom n L) → Integral n a → gen₁-by (coHomGr n L) a
  generated n a (e , p) x = k , isoFunInjective (fst e) _ _
    (sym (homPresℤ· (GroupIso→GroupHom e) a k ∙ cong (k ℤ[ ℤGroup ]·_) p ∙ rUnitℤ·ℤ k))
    where
    k : ℤ
    k = Iso.fun (fst e) x
