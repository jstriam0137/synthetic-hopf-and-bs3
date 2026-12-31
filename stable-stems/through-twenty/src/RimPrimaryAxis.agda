{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RimPrimaryAxis where

-- In degree 22 the right factor π₂₃(S¹¹) is binary. Projection
-- therefore detects ternary torsion on the left axis. The same test
-- separates projected classes from the suspension of π₂₁(S³).

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import RelativeMultiple using (Killed)
open import MultipleLift using (Divides)
open import ThreeByThree using (Period; Reflects; send)
open import PeriodCharts using (times)
open import RimLocalizedHigher using (module B)
import TorsionLifts
open IsGroupHom

X = π'Gr 21 (S₊∙ 4)
Y = π'Gr 22 (S₊∙ 11)
E = suspMapπ'Hom {A = S₊∙ 3} 20
E² = compGroupHom (suspMapπ'Hom {A = S₊∙ 5} 19) (suspMapπ'Hom {A = S₊∙ 6} 20)
E₆ = suspMapπ'Hom {A = S₊∙ 6} 20

Detect : GroupHom B.U X → Type₀
Detect r = (u : fst B.U) → Period 3 B.U u → isInIm E (fst r u) → u ≡ 1π' 22

abstract
  detect : (r : GroupHom B.U X) →
    ((u : fst B.U) → isInIm E₆ u → isInIm E (fst r u) → Period 2 B.U u) →
    Divides 3 E² → Detect r
  detect r test d u a e = sym (U.·IdR u) ∙ cong (u U.·_) (sym two) ∙ a
    where
    module U = GroupStr (snd B.U)
    two : Period 2 B.U u
    two = test u (T.map (λ { (v , t , l) → fst (suspMapπ'Hom {A = S₊∙ 5} 19) v , l })
      (TorsionLifts.lift E² 3 d u a)) e

private
  abstract
    fix : {G : Group₀} (x : fst G) → Period 3 G x → pos 40 ℤ[ G ]· x ≡ x
    fix {G} x a = cong (x H.·_) (multiply G x 13 3 ∙ cong (pos 13 ℤ[ G ]·_) a
      ∙ rUnitℤ· G (pos 13)) ∙ H.·IdR _
      where module H = GroupStr (snd G)

module At {F : Pointed₀} (j : GroupHom B.G (π'Gr 21 F))
  (p : GroupHom (π'Gr 21 F) X) (r : GroupHom B.U X)
  (d : Divides 3 j) (test : Detect r)
  (agree : (u : fst B.U) → fst p (fst j (fst B.α u)) ≡ fst r u)
  (two : Killed 2 Y) where
  G = π'Gr 21 F
  private
    module L = GroupStr (snd G)
    module V = GroupStr (snd X)
    s = Torsion.scale X (π'-comm 20 {A = S₊∙ 4}) 40

    abstract
      left : (v : fst B.G) → pos 40 ℤ[ B.G ]· v ≡ fst B.α (pos 40 ℤ[ B.U ]· fst B.left v)
      left v = B.joint _ _ (homPresℤ· B.left v (pos 40) ∙ sym (B.first _))
        (homPresℤ· B.right v (pos 40) ∙ times {Y} 20 2 two _ ∙ sym (B.second _))

      single : (v : fst B.G) → Period 3 B.G v → fst B.α (fst B.left v) ≡ v
      single v t = cong (fst B.α) (sym (fix {B.U} _ (send {n = 3} B.left v t)))
        ∙ sym (left v) ∙ fix {B.G} v t

  abstract
    reflect : Reflects 3 p
    reflect x a e = T.rec (L.is-set _ _) (λ { (z , t , l) →
      sym l ∙ cong (fst j) (sym (single z t) ∙ cong (fst B.α)
        (test _ (send {n = 3} B.left z t) T.∣ 1π' 21 , pres1 (snd E) ∙ sym e
          ∙ cong (fst p) (sym l ∙ cong (fst j) (sym (single z t))) ∙ agree _ ∣₁)
        ∙ pres1 (snd B.α)) ∙ pres1 (snd j) }) (TorsionLifts.lift j 3 d x a)

  module With (bound : Killed 120 B.U) (full : Killed 120 X)
    (covers : (x : fst G) → T.∥ Σ[ v ∈ fst B.G ] Σ[ w ∈ fst G ]
      fst j v L.· (pos 3 ℤ[ G ]· w) ≡ x ∥₁) where
    private
      abstract
        scaled : (v : fst B.G) (w : fst G) →
          fst r (pos 40 ℤ[ B.U ]· fst B.left v) ≡
          pos 40 ℤ[ X ]· fst p (fst j v L.· (pos 3 ℤ[ G ]· w))
        scaled v w = sym (agree _) ∙ cong (fst p) (cong (fst j) (sym (left v))
          ∙ homPresℤ· j v (pos 40)) ∙ homPresℤ· p _ (pos 40)
          ∙ sym (cong (pos 40 ℤ[ X ]·_) (pres· (snd p) _ _
            ∙ cong (fst p (fst j v) V.·_) (homPresℤ· p w (pos 3)))
            ∙ pres· (snd s) _ _ ∙ cong (fst s (fst p (fst j v)) V.·_)
              (sym (multiply X (fst p w) 40 3) ∙ full _) ∙ V.·IdR _)

        test-left : (u : fst B.U) (x : fst X) → isInIm E x →
          fst r (pos 40 ℤ[ B.U ]· u) ≡ x → x ≡ V.1g
        test-left u x e l = sym l ∙ cong (fst r)
          (test _ (sym (multiply B.U u 3 40) ∙ bound u)
            (T.map (λ { (v , t) → v , t ∙ sym l }) e)) ∙ pres1 (snd r)

    abstract
      separate : (x : fst X) → Period 3 X x → isInIm E x → isInIm p x → x ≡ V.1g
      separate x a e = T.rec (V.is-set _ _) (λ { (y , q) → T.rec (V.is-set _ _)
        (λ { (v , w , t) → test-left (fst B.left v) x e
          (scaled v w ∙ cong (fst s) (cong (fst p) t ∙ q) ∙ fix {X} x a) })
        (covers y) })
