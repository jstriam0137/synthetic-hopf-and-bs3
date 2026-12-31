{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TodaRightReading where

-- Compare t⟨a,b,Ev⟩ with ⟨a,b,t⟩·E²v. Only the indeterminacy
-- after multiplication has to vanish under the specified test.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
import HigherStems.TodaNaturality as Natural
import StemSeven.EtaPre as Pre
import TodaTailMultiple
open ST using (∣_∣₂)

module At {m n : ℕ} {C D : Pointed₀} (a : C →∙ D) (b : S₊∙ (suc (suc n)) →∙ C)
  (v : S₊∙ (suc m) →∙ S₊∙ (suc n)) (t : ℕ) where
  h = suspMap m v
  d = degree (suc n) t
  q = degree (suc m) t
  module A = TodaTailMultiple.On a b h t
  private module B = Natural.Pre a b d h
  module R = Natural.SameRightClass a b (d ∘∙ h) (h ∘∙ q)
  private
    module X = A.Take.Source
    module Y = B.Source
  private
    abstract
      swap : ∣ d ∘∙ h ∣₂ ≡ ∣ h ∘∙ q ∣₂
      swap = target-degree v t ∙ sym (source-degree (suc m) t h)
      after : (y : fst A.Q.L) → B.class-map y ≡ fst A.A.pre y
      after = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂ (cong (f ∘∙_) (Pre.With.to-normal h))

  private module U = GroupStr (snd A.Q.G)
  abstract
    difference : (x : fst A.Q.G) → X.Member x → (y : fst A.Q.L) → Y.Member y →
      T.∥ Σ[ u ∈ fst A.Q.L ] Σ[ z ∈ fst A.Q.R ]
        (pos t ℤ[ A.Q.G ]· fst A.A.pre u) U.· ((pos t ℤ[ A.Q.G ]· x) U.· fst A.Q.post z)
          ≡ fst A.A.pre y ∥₁
    difference x p y e = T.map (λ { (u , z , r) → u , z ,
      cong₂ U._·_ (sym (A.pre u)) (cong (U._· fst A.Q.post z) (sym (A.scale x))) ∙ r ∙ after y })
      (A.Q.difference (A.Take.candidate (x , p)) (R.candidate swap (B.candidate (y , e))))

  module Normalize (comm : Comm A.Q.G)
    (divides : (z : fst A.Q.R) → T.∥ Σ[ s ∈ fst A.Q.L ]
      pos t ℤ[ A.Q.G ]· fst A.A.pre s ≡ fst A.Q.post z ∥₁) where
    private
      module L = GroupStr (snd A.Q.L)
      module R₀ = GroupStr (snd A.Q.R)
      test = Torsion.scale A.Q.G comm t
    open IsGroupHom
    abstract
      adjust : (x : fst A.Q.G) → X.Member x → (y : fst A.Q.L) → Y.Member y →
        T.∥ Σ[ a ∈ fst A.Q.L ] pos t ℤ[ A.Q.G ]· (fst A.A.pre a U.· x) ≡ fst A.A.pre y ∥₁
      adjust x p y e = T.rec T.squash₁ (λ { (u , z , r) → T.map
        (λ { (s , q) → (u L.· s) ,
          pres· (snd test) (fst A.A.pre (u L.· s)) x
          ∙ cong (U._· fst test x) (cong (fst test) (pres· (snd A.A.pre) u s)
            ∙ pres· (snd test) (fst A.A.pre u) (fst A.A.pre s))
          ∙ sym (U.·Assoc _ _ _) ∙ cong (fst test (fst A.A.pre u) U.·_)
            (cong (U._· fst test x) q ∙ comm (fst A.Q.post z) (fst test x)) ∙ r }) (divides z) })
        (difference x p y e)

      exists : T.∥ X.Candidate ∥₁ → (y : fst A.Q.L) → Y.Member y →
        T.∥ Σ[ x ∈ fst A.Q.G ] X.Member x × (pos t ℤ[ A.Q.G ]· x ≡ fst A.A.pre y) ∥₁
      exists choices y e = T.rec T.squash₁ (λ { (x , p) → T.map
        (λ { (a , q) → (fst A.A.pre a U.· x) ,
          subst X.Member (cong (fst A.A.pre a U.·_) (cong (x U.·_) (pres1 (snd A.A.post)) ∙ U.·IdR _))
            (A.A.translate (x , p) a R₀.1g) , q }) (adjust x p y e) }) choices

  module Via {G : Group₀} (f : GroupHom A.Q.G G)
    (left : (u : fst A.Q.L) → isInKer f (pos t ℤ[ A.Q.G ]· fst A.A.pre u))
    (right : (u : fst A.Q.R) → isInKer f (fst A.Q.post u)) where
    private module Read = A.Q.Read f (λ z → cong (fst f) (A.pre z) ∙ left z) right

    abstract
      compare : (x : fst A.Q.G) → X.Member x → (y : fst A.Q.L) → Y.Member y →
        fst f (pos t ℤ[ A.Q.G ]· x) ≡ fst f (fst A.A.pre y)
      compare x p y e = cong (fst f) (sym (A.scale x)) ∙ Read.independent
        (A.Take.candidate (x , p)) (R.candidate swap (B.candidate (y , e))) ∙ cong (fst f) (after y)
