{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PowerBottom where

-- The obstruction in the actual CP⁴ family. No pointing of the
-- initial map or of its extensions is assumed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; isSetℕ)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Int using (abs)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import PowerAgreement using (T; o; Sec; Hit; module CP)
open import PowerThirdUnit using (read)
open import PowerThirdPack using (Free; raise; pack; Reject; sphere)
open import ThomSixDegree using (chart; coordinate)
import ThreeLines

X : T → Pointed₀
X x = Susp∙ (CP.coordinates 2 x)

U : T → Type₀
U x = Free (X x)

P : ℕ → (x : T) → U x → U x
P k x = raise (X x) k

private
  family : Sec U 4 → ThreeLines.Family
  family s z = pack (X (fst z)) (s z)

  degree : U o → ℕ
  degree u = abs (fst (fst coordinate) ST.∣ read ∘ fst (pack (X o) u) ∣₂) mod 3

  abstract
    vanishes : (u : U o) → Hit U 4 u → degree u ≡ 0
    vanishes u = PT.rec (isSetℕ _ _) λ { (s , p) →
      sym (cong degree p) ∙ ThreeLines.On.obstruction read (family s) }

    reject : Reject (X o)
    reject = subst Reject (sym (ua∙ {A = X o} {B = S₊∙ 6} chart refl)) sphere

abstract
  obstruction : (k : ℕ) → ¬ (k mod 3 ≡ 0) →
    ((u : U o) → Hit U 4 (P k o (P k o (P k o (P k o u))))) → ⊥
  obstruction k u h = reject coordinate k u (λ f → vanishes _ (h f))
