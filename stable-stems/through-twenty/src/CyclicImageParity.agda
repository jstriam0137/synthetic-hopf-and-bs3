{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicImageParity where

-- A homomorphism nonzero on a cyclic generator and of period two
-- detects its parity. A source comparison with odd kernel preserves
-- every parity detector.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse; Comm)
import StemThree.TwoPrimaryReadout
open import ThreeByThree using (send; Period)
open IsGroupHom

module Test {G Y : Group₀} (c : Comm G) (d : GroupHom G Y)
    (g : fst G) (p : Period 2 Y (fst d g)) (q : ¬ isInKer d g) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd Y)
    y = fst d g
    double = Torsion.scale G c 2

    abstract
      pair : {R : Group₀} (x : fst R) (n : ℕ) →
        pos (2 Cubical.Data.Nat.Base.+ n) ℤ[ R ]· x ≡
          GroupStr._·_ (snd R) (pos 2 ℤ[ R ]· x) (pos n ℤ[ R ]· x)
      pair {R} x n = GroupStr.·Assoc (snd R) x x (pos n ℤ[ R ]· x)
        ∙ cong (λ z → GroupStr._·_ (snd R) (GroupStr._·_ (snd R) x z) (pos n ℤ[ R ]· x))
          (sym (GroupStr.·IdR (snd R) x))

      half : (n : ℕ) → Period n Y y → Σ[ a ∈ fst G ] pos 2 ℤ[ G ]· a ≡ pos n ℤ[ G ]· g
      half zero r = A.1g , rUnitℤ· G (pos 2)
      half (suc zero) r = Empty.rec (q (sym (B.·IdR y) ∙ r))
      half (suc (suc n)) r = let a , t = half n (sym (B.·IdL _) ∙ cong (B._· (pos n ℤ[ Y ]· y)) (sym p) ∙ sym (pair {Y} y n) ∙ r) in
        g A.· a , pres· (snd double) g a ∙ cong ((pos 2 ℤ[ G ]· g) A.·_) t ∙ sym (pair {G} g n)

  abstract
    even : (x : fst G) → (n : ℕ) → pos n ℤ[ G ]· g ≡ x →
      isInKer d x → Σ[ z ∈ fst G ] pos 2 ℤ[ G ]· z ≡ x
    even x n t e = let z , b = half n (sym (homPresℤ· d g (pos n)) ∙ cong (fst d) t ∙ e) in z , b ∙ t

  -- The top involution is independent of the odd multiplier.
  module Eight (t : Period 8 G g) where
    private
      four = Torsion.scale G c 4
      u = pos 4 ℤ[ G ]· g

      abstract
        same : (n : ℕ) → ¬ Period n Y y → pos 4 ℤ[ G ]· (pos n ℤ[ G ]· g) ≡ u
        same zero k = Empty.rec (k refl)
        same (suc zero) k = cong (fst four) (A.·IdR g)
        same (suc (suc n)) k = cong (fst four) (pair {G} g n)
          ∙ pres· (snd four) (pos 2 ℤ[ G ]· g) (pos n ℤ[ G ]· g)
          ∙ cong (A._· pos 4 ℤ[ G ]· (pos n ℤ[ G ]· g))
            (sym (StemThree.TwoPrimaryReadout.multiply G g 4 2) ∙ t)
          ∙ A.·IdL _ ∙ same n (λ r → k (pair {Y} y n ∙ cong₂ B._·_ p r ∙ B.·IdL _))

    abstract
      value : (x : fst G) → (n : ℕ) → pos n ℤ[ G ]· g ≡ x →
        ¬ isInKer d x → pos 4 ℤ[ G ]· x ≡ u
      value x n e nz = cong (fst four) (sym e) ∙ same n (λ r → nz (cong (fst d) (sym e)
        ∙ homPresℤ· d g (pos n) ∙ r))

module Along {G K Y : Group₀} (f : GroupHom G K) (onto : isSurjective f)
    (odd : (x : fst G) → isInKer f x → Period 3 G x)
    (read : GroupHom G Y) (bit : (y : fst Y) → Period 2 Y y) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd K)
    module V = GroupStr (snd Y)

    abstract
      small : (x : fst G) → isInKer f x → isInKer read x
      small x p = sym (snd (inverse 2 3 1 1 refl) Y (fst read x) (bit (fst read x)))
        ∙ V.·IdR _ ∙ send {n = 3} read x (odd x p)

      same : (x z : fst G) → fst f x ≡ fst f z → fst read x ≡ fst read z
      same x z t = GroupTheory.·CancelR Y (V.inv (fst read z))
        (cong (fst read x V.·_) (sym (presinv (snd read) z))
          ∙ sym (pres· (snd read) x (A.inv z))
          ∙ small (x A.· A.inv z) (pres· (snd f) x (A.inv z)
            ∙ cong₂ B._·_ t (presinv (snd f) z) ∙ B.·InvR _)
          ∙ sym (V.·InvR _))

  abstract
    vanishes : (x : fst G) → (Σ[ z ∈ fst K ] pos 2 ℤ[ K ]· z ≡ fst f x) → isInKer read x
    vanishes x (z , p) = T.rec (V.is-set _ _) (λ { (v , t) →
      same x (pos 2 ℤ[ G ]· v) (sym p ∙ cong (pos 2 ℤ[ K ]·_) (sym t)
        ∙ sym (homPresℤ· f v (pos 2))) ∙ homPresℤ· read v (pos 2) ∙ bit (fst read v) }) (onto z)
