{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightFourComplement where

-- Finite search removes the need to choose a boundary map.

module Injection where
  -- With a finite ordered source and a discrete target, the first
  -- successful embedding can be chosen from a mere disjunction.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Data.Fin using (Fin; discreteFin; any?)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Sum.Base as Sum using (_⊎_)
  open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete; ¬_; EquivPresDiscrete)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer; isInjective)

  module At {G H : Group₀} {m : ℕ} (e : Fin m ≃ fst G) (d : Discrete (fst H)) where
    private
      module A = GroupStr (snd G)
      module B = GroupStr (snd H)
      compare : Discrete (fst G)
      compare = EquivPresDiscrete e discreteFin

      module For (u : GroupHom G H) where
        Bad : fst G → Type₀
        Bad x = isInKer u x × (¬ (x ≡ A.1g))

        check : (x : fst G) → Dec (Bad x)
        check x with d (fst u x) B.1g | compare x A.1g
        ... | no f | _ = no (λ z → f (fst z))
        ... | yes p | yes q = no (λ z → snd z q)
        ... | yes p | no f = yes (p , f)

        force : (x : fst G) → ¬ Bad x → isInKer u x → x ≡ A.1g
        force x f p with compare x A.1g
        ... | yes t = t
        ... | no t = Empty.rec (f (p , t))

    abstract
      decide : (u : GroupHom G H) → Dec (isInjective u)
      decide u with any? {n = m} {P = λ i → For.Bad u (fst e i)} (λ i → For.check u (fst e i))
      ... | yes (i , p , f) = no (λ h → f (h (fst e i) p))
      ... | no f = yes (λ x → For.force u x (λ v → f (invEq e x , subst (For.Bad u) (sym (secEq e x)) v)))

      choose : (u v : GroupHom G H) → T.∥ isInjective u ⊎ isInjective v ∥₁ →
        isInjective u ⊎ isInjective v
      choose u v w with decide u
      ... | yes t = Sum.inl t
      ... | no f = Sum.inr (T.rec (isPropΠ λ _ → isPropΠ λ _ → A.is-set _ _)
        (Sum.rec (λ p → Empty.rec (f p)) (λ p → p)) w)

-- Cancelling an incoming C₈ ⊕ C₄ from
--   C₈ ⊕ C₄ ⊕ C₄ ⊕ C₂ ⊕ C₂.
-- The two involutions in the source are respectively a fourth
-- multiple and a double. They cannot see the last two bits. One
-- of the two C₄ coordinates is therefore free to accompany them.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin using (Fin; fzero; fone; factorEquiv; discreteFin)
open import Cubical.Data.Sigma using (_×_; ≡-×; ≃-×)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (yes; no; Discrete)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ChosenCharts using (C; _⊕_)
open import KleinByKlein using (Model)
open import BinaryFlagChart using (Bit; Plane)
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Killed)
import PeriodCharts as P
import CrowdedBoundary
import FiniteBinaryAxes
open IsGroupHom

Z = C 8 ⊕ C 4
X = Z ⊕ Model
Y = C 4 ⊕ Model

private
  module A = GroupStr (snd (C 8))
  module B = GroupStr (snd (C 4))
  module M = GroupStr (snd Model)
  module K = GroupStr (snd Plane)
  module R = GroupStr (snd Y)
  module V = GroupStr (snd X)
  module L = GroupStr (snd Z)
  z : Fin 32 ≃ fst Z
  z = invEquiv (factorEquiv {8} {4})
  m : Fin 16 ≃ fst Model
  m = compEquiv (invEquiv (factorEquiv {4} {4}))
    (≃-× (idEquiv _) (invEquiv (factorEquiv {2} {2})))
  all : Fin 512 ≃ fst X
  all = compEquiv (invEquiv (factorEquiv {32} {16})) (≃-× z m)

  low : GroupHom X Y
  low = (λ x → snd (fst x) , snd x) , makeIsGroupHom (λ _ _ → refl)
  tail : GroupHom Y Plane
  tail = (λ x → snd (snd x)) , makeIsGroupHom (λ _ _ → refl)
  high : GroupHom (C 8) Z
  high = (λ a → a , fzero) , makeIsGroupHom (λ _ _ → refl)

  a : GroupHom Model X
  a = (λ x → (fzero , fst x) , fzero , snd x) , makeIsGroupHom (λ _ _ → refl)
  b : GroupHom Model X
  b = (λ x → L.1g , x) , makeIsGroupHom (λ _ _ → refl)

  two : Killed 2 Plane
  two = P.both {Bit} {Bit} 2 (P.period 1 1) (P.period 1 1)
  four : Killed 4 Model
  four = P.both {C 4} {Plane} 4 (P.period 3 1) (P.times {Plane} 2 2 two)
  fourth : Killed 4 Y
  fourth = P.both {C 4} {Model} 4 (P.period 3 1) four

eight : Killed 8 X
eight = P.both {Z} {Model} 8 (P.both {C 8} {C 4} 8 (P.period 7 1) (P.period 3 2))
  (P.times {Model} 2 4 four)

open import Cubical.Data.Sum.Base as Sum using (_⊎_)

-- Both possible embeddings are specified before the auxiliary
-- incoming boundary is chosen.
Success : {G : Group₀} → GroupHom X G → Type₀
Success q = isInjective (compGroupHom a q) ⊎ isInjective (compGroupHom b q)

module Select {G : Group₀} (q : GroupHom X G) (small : Bound 16 (fst G))
  (dec : Discrete (fst G)) (ok : T.∥ Success q ∥₁) where
  private
    module Try = Injection.At {G = Model} {H = G} m dec
    module Full = FiniteBinaryAxes.Full {G = G} {K = Model} 16 m small
    make : Success q → GroupEquiv Model G
    make (Sum.inl p) = Full.chart (compGroupHom a q) p
    make (Sum.inr p) = Full.chart (compGroupHom b q) p
    chosen = Try.choose (compGroupHom a q) (compGroupHom b q) ok

  chart : GroupEquiv Model G
  chart = make chosen

  abstract
    plane : (v : fst Plane) →
      fst (fst chart) (fzero , v) ≡ fst q ((fzero , fzero) , fzero , v)
    plane v = at chosen
      where
      at : (p : Success q) → fst (fst (make p)) (fzero , v) ≡ fst q ((fzero , fzero) , fzero , v)
      at (Sum.inl p) = refl
      at (Sum.inr p) = refl

module At {G : Group₀} (q : GroupHom X G) (small : Bound 16 (fst G))
  (dec : Discrete (fst G)) (d : GroupHom Z X)
  (exact : (x : fst X) → isInKer q x → isInIm d x) where
  private
    module Count = CrowdedBoundary.FromImage q {m = 16} all dec (λ l f → small l (λ j → fst q (f j)))
    h = compGroupHom d low
    u : fst Y
    u = fst h (fzero , (2 , tt))

    abstract
      mono : isInjective d
      mono = Count.injective d exact 31 (15 , refl) (equivalence-bound z (fin-bound 32))

      first : (r : Fin 8) → Period 2 (C 8) r → isInKer h (r , fzero)
      first r t = let x , p = Chart.divide 7 (C 8) idGroupEquiv 1 4 refl r t in
        cong (fst (compGroupHom high h)) (sym p) ∙ homPresℤ· (compGroupHom high h) x (pos 4)
          ∙ fourth _

      last : isInKer tail u
      last = homPresℤ· (compGroupHom h tail) (fzero , fone) (pos 2) ∙ two _

    Good : GroupHom Model X → Type₀
    Good j = (x : fst Model) → (fst low (fst j x) ≡ R.1g → x ≡ M.1g)
      × (fst low (fst j x) ≡ u → x ≡ M.1g)
    choose : Σ[ j ∈ GroupHom Model X ] Good j
    choose with discreteFin {4} (fst u) fzero
    ... | yes t = a , λ x → (λ e → ≡-× (cong fst e) (cong (fst tail) e)) ,
      λ e → ≡-× (cong fst e ∙ t) (cong (fst tail) e ∙ last)
    ... | no f = b , λ x → (λ e → cong snd e) , λ e → Empty.rec (f (sym (cong fst e)))

  inclusion : GroupHom Model X
  inclusion = fst choose
  map : GroupHom Model G
  map = compGroupHom inclusion q

  private
    abstract
      second : (x : fst Model) (r : Fin 4) → Period 2 (C 4) r →
        fst low (fst inclusion x) ≡ fst h (fzero , r) → x ≡ M.1g
      second x (0 , _) p t = fst (snd choose x) (t ∙ pres1 (snd h))
      second x (1 , _) p t = Empty.rec (snotz (cong fst p))
      second x (2 , _) p t = snd (snd choose x) t
      second x (3 , _) p t = Empty.rec (snotz (cong fst p))
      second x (4 , ()) p t

      test : (x : fst Model) → Period 2 Model x → isInKer map x → x ≡ M.1g
      test x t e = T.rec (M.is-set _ _) (λ { ((r , s) , p) →
        let k = mono (pos 2 ℤ[ Z ]· (r , s)) (homPresℤ· d (r , s) (pos 2)
              ∙ cong (pos 2 ℤ[ X ]·_) p ∙ send {n = 2} inclusion x t)
        in second x s (cong snd k) (cong (fst low) (sym p)
          ∙ cong (fst h) (sym (≡-× (A.·IdR r) (B.·IdL s)))
          ∙ pres· (snd h) (r , fzero) (fzero , s)
          ∙ cong (R._· fst h (fzero , s)) (first r (cong fst k))
          ∙ R.·IdL _) }) (exact (fst inclusion x) e)

  abstract
    injective : isInjective map
    injective x t = test x (test (pos 2 ℤ[ Model ]· x)
      (sym (multiply Model x 2 2) ∙ four x)
      (homPresℤ· map x (pos 2) ∙ cong (pos 2 ℤ[ G ]·_) t ∙ rUnitℤ· G (pos 2))) t

  chart : GroupEquiv Model G
  chart = FiniteBinaryAxes.Full.chart 16 m small map injective

  -- Both branches preserve the last two coordinates pointwise.
  abstract
    plane : (v : fst Plane) →
      fst (fst chart) (fzero , v) ≡ fst q ((fzero , fzero) , fzero , v)
    plane v with discreteFin {4} (fst u) fzero
    ... | yes _ = refl
    ... | no _ = refl

  abstract
    success : Success q
    success = select inclusion injective choice
      where
      choice : (inclusion ≡ a) ⊎ (inclusion ≡ b)
      choice with discreteFin {4} (fst u) fzero
      ... | yes _ = Sum.inl refl
      ... | no _ = Sum.inr refl
      select : (f : GroupHom Model X) → isInjective (compGroupHom f q) →
        (f ≡ a) ⊎ (f ≡ b) → Success q
      select f p = Sum.rec (λ r → Sum.inl (subst (λ j → isInjective (compGroupHom j q)) r p))
        (λ r → Sum.inr (subst (λ j → isInjective (compGroupHom j q)) r p))
