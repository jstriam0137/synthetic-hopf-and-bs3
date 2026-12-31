{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimaryLineReduction where

-- A class killed by p which generates G/pG also generates G[p]
-- when G is finitely generated. Indeed pG is then p-divisible,
-- and the determinant argument gives injectivity on that image.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm)
open import GeneratedFrames using (Generated)
open import ThreeByThree using (Period; send)
open import PrimeTransfer using (Reduced)
import FiniteDivision
import ScalarDivision
open IsGroupHom

module At {G : Group₀} (c : Comm G) (p : ℕ) (u : fst G) (tu : Period p G u) where
  module A = GroupStr (snd G)
  module D = ScalarDivision.At G c p
  V = Group→AbGroup G c
  Difference : fst G → ℕ → fst G
  Difference x n = x A.· A.inv (pos n ℤ[ G ]· u)
  Span = (x : fst G) → T.∥ Σ[ n ∈ ℕ ] D.Has (Difference x n) ∥₁
  module F = FiniteDivision.For V (pos p)
  private
    abstract
      same : (x : fst G) (n : ℕ) → fst D.P (Difference x n) ≡ fst D.P x
      same x n = pres· (snd D.P) x _ ∙ cong (fst D.P x A.·_)
        (presinv (snd D.P) _ ∙ cong A.inv (homPresℤ· D.P u (pos n)
          ∙ cong (pos n ℤ[ G ]·_) tu ∙ rUnitℤ· G _) ∙ sym (A.·IdL _) ∙ A.·InvR _)
        ∙ A.·IdR _

      covers : Span → F.Covers {W = V} D.P
      covers s x = T.rec T.squash₁ (λ { (n , h) → T.map
        (λ { (z , e) → z , cong (fst D.P) e ∙ same x n }) h }) (s x)

  abstract
    reduced : Generated V → Span → Reduced p G
    reduced gen s x t = T.rec (A.is-set _ _) (λ { (h , e) → sym (e x)
      ∙ sym (homPresℤ· h (fst D.P x) (pos p)) ∙ cong (fst h) t ∙ pres1 (snd h) })
      (F.finite {W = V} D.P gen (covers s))

    spans : Span → Reduced p G → (x : fst G) → Period p G x →
      T.∥ Σ[ n ∈ ℕ ] pos n ℤ[ G ]· u ≡ x ∥₁
    spans s red x t = T.rec T.squash₁ (λ { (n , h) → T.map (λ { (z , e) → n ,
      GroupTheory.·CancelR G (A.inv (pos n ℤ[ G ]· u))
        (A.·InvR _ ∙ sym (red z (cong (fst D.P) e ∙ same x n ∙ t)) ∙ e) }) h }) (s x)

    image : {H : Group₀} (b : Comm H) (f : GroupHom G H) → Span → isInKer f u →
      (x : fst G) → ScalarDivision.At.Has H b p (fst f x)
    image {H} b f s k x = T.rec T.squash₁ (λ { (n , d) → T.map
      (λ { (z , e) → fst f z , sym (homPresℤ· f z (pos p))
        ∙ cong (fst f) e ∙ pres· (snd f) x _
        ∙ cong (fst f x B.·_) (presinv (snd f) _ ∙ cong B.inv
          (homPresℤ· f u (pos n) ∙ cong (pos n ℤ[ H ]·_) k ∙ rUnitℤ· H _)
          ∙ sym (B.·IdL _) ∙ B.·InvR _) ∙ B.·IdR _ }) d }) (s x)
      where module B = GroupStr (snd H)
