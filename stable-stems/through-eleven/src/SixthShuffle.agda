{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthShuffle where

private
  module SixthBracket where
    -- The unstable threefold bracket on S⁶ has a fixed image on S¹⁰.
    -- At the intermediate spheres no control of indeterminacy is needed.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base using (π'; 1π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import SuspensionComposition using (S; iterate; raise)
    open import SuspendedClasses using (normalize)
    open import LowProducts using (ν; η)
    import HigherStems.Toda as Brackets
    import TodaPairRaise
    import TodaIndeterminacy
    import NuBar
    open ST using (∣_∣₂)

    module Twice {a b c d : ℕ} (f : S c →∙ S d) (g : S b →∙ S c) (h : S a →∙ S b) where
      private
        module A = TodaPairRaise.Twice f g h (suspMap c f) (suspMap b g) (suspMap a h)
          (raise c d 2 f) (raise b c 2 g) (raise a b 2 h)
      module Start = Brackets.Bracket f g h
      module End = Brackets.Bracket (raise c d 2 f) (raise b c 2 g) (raise a b 2 h)
      abstract
        send : (x : Start.Classes) → Start.Member x → End.Member (fst (iterate (suc a) d 2) x)
        send = A.send (cong ∣_∣₂ (normalize c f)) (cong ∣_∣₂ (normalize b g))
          (cong ∣_∣₂ (normalize a h)) (cong ∣_∣₂ (normalize (suc c) (suspMap c f)))
          (cong ∣_∣₂ (normalize (suc b) (suspMap b g)))
          (cong ∣_∣₂ (normalize (suc a) (suspMap a h)))

    module Start = Brackets.Bracket (ν 1) (η 6) (ν 5)
    private
      module First = Twice (ν 1) (η 6) (ν 5)
      module Second = Twice (ν 3) (η 8) (ν 7)
      module Stable = TodaIndeterminacy.Spheres NuBar.ν₁₀ NuBar.η₁₃ NuBar.ν₁₄

    abstract
      marked : (x : π' 14 (S₊∙ 6)) → Start.Member x → fst (iterate 13 5 4) x ≡ NuBar.ν̄
      marked x p = sym (NuBar.unique _ (subst (λ X → X) (sym (Stable.agree _))
        (Second.send _ (First.send x p))))

-- Choose the right bracket ⟨η,ν,2ν⟩ on S⁷ first. After raising it
-- twice, its left nullhomotopy supplies exactly the missing choice in
-- ⟨ν,η,ν⟩ on S⁶. The shuffle therefore produces a double suspension
-- on the right, with no need to identify the right bracket itself.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SuspensionComposition using (iterate; raise)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSixth using (sixth-stem)
open import LowProducts using (ν; η; η·ν; ν·η)
open import SevenDescent using (upper)
open SixthBracket using (marked; module Twice)
import NuBar
import TodaIndeterminacy
import NineSpectrumShuffle
open ST using (∣_∣₂)
open IsGroupHom

post = π'∘∙Hom 16 (ν 1)
private
  B = π'Gr 16 (S₊∙ 6)
  V = π'Gr 14 (S₊∙ 7)
  module Seven = GroupStr (snd V)
  pre : π' 14 (S₊∙ 6) → fst B
  pre = ST.map (_∘∙ ν 9)

  k = ν 6 ∘∙ degree 13 2
  K = raise 13 10 2 k
  module Raise = Twice (η 4) (ν 3) k
  module Pair = NineSpectrumShuffle.At (ν 1) (η 6) (ν 5) K
  module Right = TodaIndeterminacy.Spheres (η 6) (ν 5) K
  module Left = TodaIndeterminacy.Spheres (ν 1) (η 6) (ν 5)

  abstract
    null : ∣ ν 3 ∘∙ k ∣₂ ≡ 1π' 14
    null = cong (fst (π'∘∙Hom 13 (ν 3))) (source-degree 13 2 (ν 6))
      ∙ homPresℤ· (π'∘∙Hom 13 (ν 3)) ∣ ν 6 ∣₂ (pos 2)
      ∙ Chart.period 1 _ (sixth-stem 0) _

    partner : T.∥ Σ[ b ∈ fst V ] Pair.R.InBracket (fst upper b) ∥₁
    partner = T.map (λ { (b , t) → b , subst (λ X → X) (sym (Right.agree _))
      (Raise.send b t) }) (Raise.Start.from-null-classes (η·ν 1) null)

    twice : ∣ suspMap 15 K ∣₂ ≡ pos 2 ℤ[ π'Gr 16 (S₊∙ 14) ]· ∣ ν 9 ∣₂
    twice = cong (fst (iterate 13 10 3)) (source-degree 13 2 (ν 6))
      ∙ homPresℤ· (iterate 13 10 3) ∣ ν 6 ∣₂ (pos 2)

    scalar : (f : S₊∙ 14 →∙ S₊∙ 6) →
      ∣ f ∘∙ suspMap 15 K ∣₂ ≡ pos 2 ℤ[ B ]· pre ∣ f ∣₂
    scalar f = cong (fst (π'∘∙Hom 16 f)) twice ∙ homPresℤ· (π'∘∙Hom 16 f) ∣ ν 9 ∣₂ (pos 2)

    first : T.∥ Pair.L.Left ∥₁
    first = Iso.fun ST.PathIdTrunc₀Iso (ν·η 0)

  Solution = Σ[ u ∈ π' 14 (S₊∙ 6) ] Σ[ b ∈ fst V ]
    (fst (iterate 13 5 4) u ≡ NuBar.ν̄) ×
    (pos 2 ℤ[ B ]· pre u ≡ fst post (fst upper b))

  abstract
    combine : (b : fst V) (p : Pair.L.Left) (q : Pair.R.Left) (r : Pair.R.Right) →
      Pair.R.value q r ≡ fst upper b → Solution
    combine b p q r e = Pair.L.value p q , Seven.inv b ,
      marked _ (subst (λ X → X) (Left.agree _) T.∣ p , q , refl ∣₁) ,
      (sym (scalar (Pair.L.extension p ∘∙ Pair.L.coextension q))
        ∙ Pair.With.shuffle p q r (isConnectedSubtr 3 4 (sphereConnected 6))
        ∙ cong (GroupStr.inv (snd B)) (cong (fst post) e)
        ∙ sym (presinv (snd post) (fst upper b))
        ∙ cong (fst post) (sym (presinv (snd upper) b)))

abstract
  exists : T.∥ Σ[ u ∈ π' 14 (S₊∙ 6) ] Σ[ b ∈ π' 15 (S₊∙ 7) ]
    (fst (iterate 13 5 4) u ≡ NuBar.ν̄) ×
    (pos 2 ℤ[ π'Gr 16 (S₊∙ 6) ]· ST.map (_∘∙ ν 9) u ≡ fst post (fst upper b)) ∥₁
  exists = T.rec T.squash₁ (λ { (b , h) → T.map2
    (λ { p (q , r , e) → combine b p q r e }) first h }) partner
