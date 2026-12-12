{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ShorterPeriod where

-- Remove one factor of three in both annihilators and replace the
-- middle factor of the stable splitting by its nine-torsion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_; _^_; ·-comm)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.StableSplit using (Period; extension; along)
open import StemSeven.CoprimeSplit using (product)
import StemSeven.TorsionTransfer as TT
import StemSeven.TorsionBridge as B

abstract
  low : (S : Group₀) → Period S 46080 →
    ((x : fst S) → pos 9 ℤ[ S ]· x ≡ GroupStr.1g (snd S) →
      pos 3 ℤ[ S ]· x ≡ GroupStr.1g (snd S)) → Period S 15360
  low S p short x = multiply S x 3 5120
    ∙ short _ (sym (multiply S x 9 5120) ∙ p x)

module On (S G K : Group₀) (comm : TT.Comm G) (bridge : GroupEquiv G K)
  (E : GroupHom S G) (p : Period S 15360)
  (times : (x : fst G) → isInIm E (pos 48 ℤ[ G ]· x)) where
  open B.Along G K comm bridge using (module Stable)
  private
    module H = GroupStr (snd K)
    act : ℕ → fst K → fst K
    act i = pos i ℤ[ K ]·_

  abstract
    high : Period G 737280
    high = extension E 15360 48 p times
    stable : Period K 737280
    stable = along bridge 737280 high

    step : (x : fst K) → act 27 x ≡ H.1g → act 9 x ≡ H.1g
    step x e = sym (snd (TT.inverse 27 81920 14 42477 refl) K (act 9 x)
      (homPresℤ· (Stable.scale 27) x (pos 9) ∙ cong (act 9) e ∙ rUnitℤ· K (pos 9)))
      ∙ cong (act 14) (sym (multiply K x 81920 9) ∙ stable x)
      ∙ rUnitℤ· K (pos 14)

  private
    pow : ℕ → ℕ
    pow 0 = 9
    pow (suc k) = pow k · 3

    value : (k : ℕ) → 3 ^ suc (suc k) ≡ pow k
    value 0 = refl
    value (suc k) = cong (3 ·_) (value k) ∙ ·-comm 3 (pow k)

    reduce : (k : ℕ) (x : fst K) → act (pow k) x ≡ H.1g → act 9 x ≡ H.1g
    reduce 0 x e = e
    reduce (suc k) x e = step x (multiply K x 9 3 ∙ reduce k (act 3 x)
      (sym (multiply K x (pow k) 3) ∙ e))

    include : (n : ℕ) → fst (Stable.group 9) → fst (Stable.group (3 ^ suc (suc n)))
    include n (x , e) = x , cong (λ k → act k x) (·-comm 3 (3 ^ suc n))
      ∙ go n x e
      where
      go : (k : ℕ) (z : fst K) → act 9 z ≡ H.1g → act (3 ^ suc k · 3) z ≡ H.1g
      go 0 z u = u
      go (suc k) z u = cong (λ i → act i z) (sym (Cubical.Data.Nat.·-assoc 3 (3 ^ suc k) 3))
        ∙ multiply K z 3 (3 ^ suc k · 3) ∙ cong (act 3) (go k z u) ∙ rUnitℤ· K (pos 3)

  abstract
    killed : (n : ℕ) (x : fst K) → act (3 ^ suc (suc n)) x ≡ H.1g → act 9 x ≡ H.1g
    killed n x e = reduce n x (cong (λ i → act i x) (sym (value n)) ∙ e)

    bounded : Bound 9 (fst (Stable.group 27)) →
      (n : ℕ) → Bound 9 (fst (Stable.group (3 ^ suc (suc n))))
    bounded b n l f = T.map (λ { (labels , sound) → labels , λ i j e →
      kerGroup≡ (Stable.scale _) (cong fst (sound i j e)) })
      (b l λ i → include 1 (fst (f i) , killed n (fst (f i)) (snd (f i))))

  private
    bij : BijectionIso (Stable.group 9) (Stable.group 27)
    BijectionIso.fun bij = include 1 , makeIsGroupHom (λ _ _ → kerGroup≡ (Stable.scale 27) refl)
    BijectionIso.inj bij x e = kerGroup≡ (Stable.scale 9) (cong fst e)
    BijectionIso.surj bij (x , e) = T.∣ (x , step x e) , kerGroup≡ (Stable.scale 27) refl ∣₁

  chart : GroupEquiv (Stable.group 9) (Stable.group 27)
  chart = BijectionIsoToGroupEquiv bij

  Full : ℕ → Type₀
  Full m = GroupEquiv (DirProd (ℤGroup/ 5) (DirProd (Stable.group m) (Stable.group 16384))) K
  split : Full 27 → Full 9
  split = compGroupEquiv (product idGroupEquiv (product chart idGroupEquiv))
