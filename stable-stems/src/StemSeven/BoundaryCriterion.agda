{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.BoundaryCriterion where

private
  module OddImage where
    -- The image of an element of exact order fifteen in a cyclic group
    -- of order 240 generates every sixteenth multiple. The construction
    -- produces actual preimages and needs no commutativity in the source.
    open import Cubical.Foundations.Prelude hiding (lift)
    open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
    open import Cubical.Data.Nat.Base using (ℕ; _·_; _≡ᵇ_)
    open import Cubical.Data.Nat.Properties using (≡→≡ᵇ; ≡ᵇ→≡; ·-comm)
    open import Cubical.Data.Nat.Mod using (_mod_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Bool.Base using (Bool; Bool→Type; true; false; not; _or_)
    open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
    open import Cubical.Data.Unit using (tt)
    import Cubical.Data.Empty as Empty
    import Cubical.HITs.PropositionalTruncation as PT
    open import Cubical.Relation.Nullary.Base using (¬_)
    open import Cubical.Algebra.Group.Base using (Group; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; IsGroupHom; isInIm)
    open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.Residues using (each; reduce)

    private
      T = ℤGroup/ 240
      zero sixteen : Fin 240
      zero = 0 , tt
      sixteen = 16 , tt

      -- Inverses of the units modulo fifteen. All other entries are
      -- irrelevant and the conditional congruence is checked on Fin 240.
      inverse : ℕ → ℕ
      inverse 1  = 1
      inverse 2  = 8
      inverse 4  = 4
      inverse 7  = 13
      inverse 8  = 2
      inverse 11 = 11
      inverse 13 = 7
      inverse 14 = 14
      inverse _  = 0
      scalar : ℕ → ℕ
      scalar n = inverse (n mod 15)
      kills : ℕ → ℕ → Bool
      kills k i = ((k · i) mod 240) ≡ᵇ 0
      hits : ℕ → Bool
      hits i = ((scalar i · i) mod 240) ≡ᵇ 16
      check : ℕ → Bool
      check i = not (kills 15 i) or (kills 5 i or (kills 3 i or hits i))

      apply : (a b c d : Bool) → Bool→Type (not a or (b or (c or d))) →
        Bool→Type a → ¬ Bool→Type b → ¬ Bool→Type c → Bool→Type d
      apply true true c d _ _ nb _ = Empty.rec (nb tt)
      apply true false true d _ _ _ nc = Empty.rec (nc tt)
      apply true false false d p _ _ _ = p

      abstract
        solve : (i : Fin 240) → ¬ pos 5 ℤ[ T ]· i ≡ zero → ¬ pos 3 ℤ[ T ]· i ≡ zero →
          pos 15 ℤ[ T ]· i ≡ zero → pos (scalar (fst i)) ℤ[ T ]· i ≡ sixteen
        solve i five three period = toℕ-injective {k = 240} (reduce 239 i (scalar (fst i))
          ∙ ≡ᵇ→≡ (apply (kills 15 (fst i)) (kills 5 (fst i)) (kills 3 (fst i)) (hits (fst i))
            (each 240 check tt i) (≡→≡ᵇ (sym (reduce 239 i 15) ∙ cong fst period))
            (λ p → five (toℕ-injective {k = 240} (reduce 239 i 5 ∙ ≡ᵇ→≡ p)))
            (λ p → three (toℕ-injective {k = 240} (reduce 239 i 3 ∙ ≡ᵇ→≡ p)))))

        swap : (j : Fin 240) → pos (fst j) ℤ[ T ]· sixteen ≡ pos 16 ℤ[ T ]· j
        swap j = toℕ-injective {k = 240} (reduce 239 sixteen (fst j)
          ∙ cong (_mod 240) (·-comm (fst j) 16) ∙ sym (reduce 239 j 16))

    module From {ℓ ℓ' : Level} {A : Group ℓ} {G : Group ℓ'} (f : GroupHom A G)
      (e : GroupEquiv (ℤGroup/ 240) G) (a : fst A)
      (five : ¬ pos 5 ℤ[ G ]· fst f a ≡ GroupStr.1g (snd G))
      (three : ¬ pos 3 ℤ[ G ]· fst f a ≡ GroupStr.1g (snd G))
      (period : pos 15 ℤ[ G ]· fst f a ≡ GroupStr.1g (snd G)) where
      private
        module G = GroupStr (snd G)
        h = GroupEquiv→GroupHom e
        chart = fst (fst e)
        back = invEq (fst e)
        sec = secEq (fst e)
        i = back (fst f a)
        c = scalar (fst i)
        unit : chart zero ≡ G.1g
        unit = IsGroupHom.pres1 (snd e)
        power : (n : ℕ) → chart (pos n ℤ[ T ]· i) ≡ pos n ℤ[ G ]· fst f a
        power n = homPresℤ· h i (pos n) ∙ cong (pos n ℤ[ G ]·_) (sec (fst f a))
        read : (n : ℕ) → pos n ℤ[ T ]· i ≡ zero → pos n ℤ[ G ]· fst f a ≡ G.1g
        read n p = sym (power n) ∙ cong chart p ∙ unit
        closes : pos 15 ℤ[ T ]· i ≡ zero
        closes = sym (retEq (fst e) _) ∙ cong back (power 15 ∙ period ∙ sym unit) ∙ retEq (fst e) zero
        first : fst f (pos c ℤ[ A ]· a) ≡ chart sixteen
        first = homPresℤ· f a (pos c) ∙ sym (power c) ∙ cong chart
          (solve i (λ p → five (read 5 p)) (λ p → three (read 3 p)) closes)

      lift : (g : fst G) → Σ[ b ∈ fst A ] fst f b ≡ pos 16 ℤ[ G ]· g
      lift g = (pos k ℤ[ A ]· (pos c ℤ[ A ]· a)) ,
        (homPresℤ· f (pos c ℤ[ A ]· a) (pos k)
        ∙ cong (pos k ℤ[ G ]·_) first ∙ sym (homPresℤ· h sixteen (pos k))
        ∙ cong chart (swap j) ∙ homPresℤ· h j (pos 16) ∙ cong (pos 16 ℤ[ G ]·_) (sec g))
        where
        j = back g
        k = fst j

      image : (g : fst G) → isInIm f (pos 16 ℤ[ G ]· g)
      image g = PT.∣ lift g ∣₁

-- Identify the obstruction both as 3-torsion in a quotient and,
-- given an odd class on S³, as a necessary condition for order 240.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Nat using (ℕ; ·-comm)
open import Cubical.Data.Int using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetQuotients as SQ
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.SixBound using (module C)
open import StemSeven.SixKernel using (E)
open import StemSeven.Projection using (Projection; SphereFibre; G)
open import StemSeven.Reduction using (module GG)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.JamesThirdCell using (Nonzero)
open import StemSeven.JamesResidual using (TwoCosets)
open import StemSeven.SixCosets using (six-zero)
open import StemSeven.SixOdd using (two-zero)
open import StemSeven.FromThree using (S)
open import StemSeven.TripleBottom using (OddThree)
open import StemSeven.BoundaryConverse public using (NoThree; Descent; module Q)
open import StemSeven.Main using (StableStem)
open import StemSeven.Stable using (from-spectrum)
import StemSeven.SixKernel as L
import StemSeven.BoundaryConverse as D

Multiple : ℕ → Type₀
Multiple n = (g : fst G) → isInIm E (pos n ℤ[ G ]· g)

Killed : ℕ → Type₀
Killed n = (y : fst C.Q) → pos n ℤ[ C.Q ]· y ≡ Q.1g

abstract
  quotient-exponent : (n : ℕ) → Multiple n → Killed n
  quotient-exponent n down y = T.rec (Q.is-set _ _)
    (λ { (g , p) → cong (pos n ℤ[ C.Q ]·_) (sym p) ∙ sym (homPresℤ· C.project g (pos n))
      ∙ C.kills _ (down g) }) (SQ.[]surjective y)

  from-exponent : (n : ℕ) → Killed n → Multiple n
  from-exponent n exp g = C.kernel _ (homPresℤ· C.project g (pos n) ∙ exp (fst C.project g))

  no-three : Killed 16 → NoThree
  no-three exp y killed = sym (cong (y Q.·_) (multiply C.Q y 5 3
    ∙ cong (pos 5 ℤ[ C.Q ]·_) killed ∙ rUnitℤ· C.Q (pos 5)) ∙ Q.·IdR y) ∙ exp y

  lower-exponent : Killed 48 → NoThree → Killed 16
  lower-exponent exp no y = no _ (sym (multiply C.Q y 3 16) ∙ exp y)

module On (q : Map) (s : Chart q) (e : isContr (π' 11 (S₊∙ 7)))
  (h : Projection) (t : SphereFibre h) where
  private
    module R = D.On e h t
    module A = L.On q s e h t
    module U = GroupStr (snd S)
    open IsGroupHom

  abstract
    times-48 : Multiple 48
    times-48 = A.descend six-zero

    killed-48 : Killed 48
    killed-48 = quotient-exponent 48 times-48

    times-16 : TwoCosets → Descent
    times-16 b = A.descend-two (two-zero b)

    -- The kernel is killed by eight. On a class annihilated by
    -- fifteen this implies reflection of all relations.
    reflect : (a : fst S) → pos 15 ℤ[ S ]· a ≡ U.1g → (n : ℕ) →
      pos n ℤ[ G ]· fst E a ≡ GG.1g → pos n ℤ[ S ]· a ≡ U.1g
    reflect a period n rel = sym (cong (v U.·_) short ∙ U.·IdR v)
      ∙ multiply S v 2 8 ∙ cong (pos 2 ℤ[ S ]·_) (A.kernel v (homPresℤ· E a (pos n) ∙ rel))
      ∙ rUnitℤ· S (pos 2)
      where
      v : fst S
      v = pos n ℤ[ S ]· a
      short : pos 15 ℤ[ S ]· v ≡ U.1g
      short = sym (multiply S a 15 n) ∙ cong (λ i → pos i ℤ[ S ]· a) (·-comm 15 n)
        ∙ multiply S a n 15 ∙ cong (pos n ℤ[ S ]·_) period ∙ rUnitℤ· S (pos n)

    from-stable : OddThree → StableStem → Descent
    from-stable (a , p , r , u) i = OddImage.From.image E (from-spectrum i) a
      (λ eq → r (reflect a p 5 eq)) (λ eq → u (reflect a p 3 eq))
      (sym (homPresℤ· E a (pos 15)) ∙ cong (fst E) p ∙ pres1 (snd E))

    required : OddThree → T.∥ StableStem ∥₁ → Nonzero
    required a = T.rec (isPropΠ (λ _ → isProp⊥)) (λ i → R.necessary (from-stable a i))

  module With (two : Nonzero → TwoCosets) where
    abstract
      descent-iff : Nonzero ≃ Descent
      descent-iff = R.iff (λ nz → times-16 (two nz))

      torsion-iff : Nonzero ≃ NoThree
      torsion-iff = propBiimpl→Equiv (isPropΠ (λ _ → isProp⊥))
        (isPropΠ (λ _ → isPropΠ (λ _ → Q.is-set _ _)))
        (λ nz → no-three (quotient-exponent 16 (times-16 (two nz))))
        (λ no → R.necessary (from-exponent 16 (lower-exponent killed-48 no)))

      stable-iff : (a : OddThree) → (Nonzero → StableStem) → T.∥ StableStem ∥₁ ≃ Nonzero
      stable-iff a enough = propBiimpl→Equiv T.squash₁ (isPropΠ (λ _ → isProp⊥))
        (required a) (λ nz → T.∣ enough nz ∣₁)
