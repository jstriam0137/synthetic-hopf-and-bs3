{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MooreLow where

-- Low-dimensional terms around the two Moore columns. The suspension
-- onto π₉ S⁵ and the quaternionic splitting of its source show that
-- this entire unstable term is killed by two.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedFun≤; isConnectedSuc→isSurjection)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap
  using (suspMapπ'Hom; isConnectedSuspMap; isSurjectiveSuspMap)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (group-surjection-bound)
open import StemThree.SmallSphereBounds using (five-four-bound; five-three-bound)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemSeven.JamesFourth using (E₄; first-onto)
open import StemSeven.JamesDescent using (module Tiny)
open import StemSeven.CircleExponents using (Exponent; seven)
import StemSeven.JamesCoordinates as C

send : {G H : Group₀} (n : ℕ) (h : GroupHom G H) → Exponent n G →
  (x : fst H) → isInIm h x → pos n ℤ[ H ]· x ≡ GroupStr.1g (snd H)
send {H = H} n h e x = T.rec (GroupStr.is-set (snd H) _ _) λ { (y , p) →
  cong (pos n ℤ[ H ]·_) (sym p) ∙ sym (homPresℤ· h y (pos n))
  ∙ cong (fst h) (e y) ∙ IsGroupHom.pres1 (snd h) }

private
  double : (G : Group₀) → Bound 2 (fst G) → Exponent 2 G
  double G b x = cong (GroupStr._·_ (snd G) x) (GroupStr.·IdR (snd G) x) ∙ Tiny.square G b x

  raise : (k : ℕ) → Bound 2 (π' (3 + k) (S₊∙ (2 + k)))
      → Bound 2 (π' (4 + k) (S₊∙ (3 + k)))
  raise k = group-surjection-bound (suspMapπ'Hom {A = S₊∙ (2 + k)} (2 + k))
    (isSurjectiveSuspMap k)

  step : (k : ℕ) → 1 ≤ ((2 + k) + (3 + k) ∸ (4 + k))
      → Bound 2 (π' (5 + k) (S₊∙ (3 + k)))
      → Bound 2 (π' (6 + k) (S₊∙ (4 + k)))
  step k conn = group-surjection-bound
    (suspMapπ'Hom {A = S₊∙ (3 + k)} (4 + k))
    (ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
      T.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
        (isConnectedSuc→isSurjection {n = 0}
          (isConnectedFun≤ 1 _ _ conn (isConnectedSuspMap (4 + k) (2 + k))) f))

abstract
  eight-seven : Exponent 2 (π'Gr 7 (S₊∙ 7))
  eight-seven = double _ (raise 4 (raise 3 (raise 2 five-four-bound)))

  nine-seven : Exponent 2 (π'Gr 8 (S₊∙ 7))
  nine-seven = double _ (step 3 (3 , refl) (step 2 (2 , refl) (step 1 (1 , refl)
    (step 0 (0 , refl) five-three-bound))))

module On (q : Map) (s : Chart q) (eta : EtaOnto) where
  private
    module L = C.On q s 6
    module A = GroupStr (snd L.A)
    module D = GroupStr (snd L.D)
    open IsGroupHom
    scale : GroupHom L.A L.A
    scale = (pos 2 ℤ[ L.A ]·_) , makeIsGroupHom (ℤ·isHom (pos 2) (Group→AbGroup L.A (π'-comm 6)))

  abstract
    eight-four : Exponent 2 L.A
    eight-four x = sym same ∙ send 2 (L.Q.A→B 7) eight-seven diff
      (L.Q.Ker-B→fib⊂Im-A→B 6 diff null)
      where
      y diff : fst L.A
      y = fst L.E (fst (L.representative x))
      diff = x A.· A.inv y
      null : isInKer L.∂ diff
      null = pres· (snd L.∂) x _ ∙ cong (fst L.∂ x D.·_)
        (presinv (snd L.∂) y ∙ cong D.inv (snd (L.representative x))) ∙ D.·InvR _
      kill : isInKer scale y
      kill = send 2 L.E (seven eta) y T.∣ fst (L.representative x) , refl ∣₁
      same : fst scale diff ≡ fst scale x
      same = pres· (snd scale) x _ ∙ cong (fst scale x A.·_)
        (presinv (snd scale) y ∙ cong A.inv kill ∙ GroupTheory.inv1g L.A) ∙ A.·IdR _

    nine-five : Exponent 2 (π'Gr 8 (S₊∙ 5))
    nine-five x = send 2 E₄ eight-four x (first-onto x)
