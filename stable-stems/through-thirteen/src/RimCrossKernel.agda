{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimCrossKernel where

-- A cyclic image up to a multiplier controls the kernel of any map
-- detecting an infinite cyclic direction. We only need to commute
-- powers of a single element.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_) renaming (_·_ to _*_)
open import Cubical.Data.Int using (ℤ; pos; negsuc; ·Comm) renaming (_·_ to _×_)
open import Cubical.Data.Empty using (⊥)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; ℤ·≡·; ℤ·-negsuc; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

private
  module Powers (G : Group₀) where
    module X = GroupStr (snd G)
    Free : fst G → Type₀
    Free x = (n : ℕ) → pos (suc n) ℤ[ G ]· x ≡ X.1g → ⊥

    abstract
      nested : (x : fst G) (k l : ℤ) → (k × l) ℤ[ G ]· x ≡ k ℤ[ G ]· (l ℤ[ G ]· x)
      nested x k l = cong (_ℤ[ G ]· x) (ℤ·≡· k l)
        ∙ homPresℤ· ((_ℤ[ G ]· x) , makeIsGroupHom (distrℤ· G x)) l k

      swap : (x : fst G) (k l : ℤ) → k ℤ[ G ]· (l ℤ[ G ]· x) ≡ l ℤ[ G ]· (k ℤ[ G ]· x)
      swap x k l = sym (nested x k l) ∙ cong (_ℤ[ G ]· x) (·Comm k l) ∙ nested x l k

      step : (n : ℕ) (x : fst G) → Free x → Free (pos (suc n) ℤ[ G ]· x)
      step n x f m p = f (n + m * suc n) (multiply G x (suc m) (suc n) ∙ p)

      unique : (x : fst G) → Free x → (k : ℤ) → k ℤ[ G ]· x ≡ X.1g → k ≡ pos 0
      unique x f (pos zero) p = refl
      unique x f (pos (suc m)) p = Empty.rec (f m p)
      unique x f (negsuc m) p = Empty.rec (f m (sym (GroupTheory.invInv G _)
        ∙ cong X.inv (sym (ℤ·-negsuc G m x) ∙ p) ∙ GroupTheory.inv1g G))

module At {A H D : Group₀} (p : GroupHom A H) (d : GroupHom A D) (z : fst H)
    (infinite : (n : ℕ) → pos (suc n) ℤ[ H ]· z ≡ GroupStr.1g (snd H) → ⊥)
    (hit : isInIm p (pos 24 ℤ[ H ]· z))
    (two : (x : fst A) → isInKer d x → pos 2 ℤ[ A ]· x ≡ GroupStr.1g (snd A))
    (a : fst D) (line : (x : fst A) → T.∥ Σ[ k ∈ ℤ ] pos 4 ℤ[ D ]· fst d x ≡ k ℤ[ D ]· a ∥₁) where

  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd H)
    module Z = GroupStr (snd D)
    module R = Powers H
    u = pos 24 ℤ[ H ]· z
    v = pos 4 ℤ[ H ]· u
    four : fst A → fst A
    four x = pos 4 ℤ[ A ]· x

    abstract
      zero-coefficient : (k : ℤ) → pos 2 ℤ[ H ]· (k ℤ[ H ]· v) ≡ Y.1g → k ≡ pos 0
      zero-coefficient k q = R.unique _ (R.step 1 v (R.step 3 u (R.step 23 z infinite))) k
        (R.swap v k (pos 2) ∙ q)

    module Compare (x y : fst A) (px : isInKer p x) (py : fst p y ≡ u)
        (k l : ℤ) (dx : pos 4 ℤ[ D ]· fst d x ≡ k ℤ[ D ]· a)
        (dy : pos 4 ℤ[ D ]· fst d y ≡ l ℤ[ D ]· a) where
      b = k ℤ[ A ]· four y
      c = l ℤ[ A ]· four x
      r = b X.· X.inv c
      abstract
        same : fst d b ≡ fst d c
        same = homPresℤ· d (four y) k ∙ cong (k ℤ[ D ]·_) (homPresℤ· d y (pos 4) ∙ dy)
          ∙ Powers.swap D a k l
          ∙ sym (homPresℤ· d (four x) l ∙ cong (l ℤ[ D ]·_) (homPresℤ· d x (pos 4) ∙ dx))

        small : pos 2 ℤ[ A ]· r ≡ X.1g
        small = two r (pres· (snd d) b (X.inv c)
          ∙ cong₂ Z._·_ same (presinv (snd d) c) ∙ Z.·InvR _)

        read : fst p r ≡ k ℤ[ H ]· v
        read = pres· (snd p) b (X.inv c)
          ∙ cong₂ Y._·_ (homPresℤ· p (four y) k
            ∙ cong (k ℤ[ H ]·_) (homPresℤ· p y (pos 4) ∙ cong (pos 4 ℤ[ H ]·_) py))
            (presinv (snd p) c ∙ cong Y.inv (homPresℤ· p (four x) l
              ∙ cong (l ℤ[ H ]·_) (homPresℤ· p x (pos 4)
                ∙ cong (pos 4 ℤ[ H ]·_) px ∙ rUnitℤ· H (pos 4)) ∙ rUnitℤ· H l)
              ∙ GroupTheory.inv1g H) ∙ Y.·IdR _

        bound : pos 8 ℤ[ A ]· x ≡ X.1g
        bound = multiply A x 2 4 ∙ two (four x) (homPresℤ· d x (pos 4) ∙ dx ∙
          cong (_ℤ[ D ]· a) (zero-coefficient k
            (cong (pos 2 ℤ[ H ]·_) (sym read) ∙ sym (homPresℤ· p r (pos 2)) ∙ cong (fst p) small ∙ pres1 (snd p))))

  abstract
    eight : (x : fst A) → isInKer p x → pos 8 ℤ[ A ]· x ≡ X.1g
    eight x px = T.rec (X.is-set _ _) (λ { (y , py) → T.rec2 (X.is-set _ _)
      (λ { (k , dx) (l , dy) → Compare.bound x y px py k l dx dy }) (line x) (line y) }) hit
